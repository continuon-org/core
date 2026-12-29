package org.continuon.aegis

import android.annotation.SuppressLint
import android.content.Context
import android.graphics.ImageFormat
import android.graphics.SurfaceTexture
import android.hardware.camera2.CameraCaptureSession
import android.hardware.camera2.CameraCharacteristics
import android.hardware.camera2.CameraDevice
import android.hardware.camera2.CameraManager
import android.hardware.camera2.CaptureRequest
import android.hardware.camera2.params.OutputConfiguration
import android.hardware.camera2.params.SessionConfiguration
import android.media.ImageReader
import android.os.Handler
import android.os.HandlerThread
import android.util.Size
import android.view.Surface
import android.view.TextureView
import com.google.zxing.BarcodeFormat
import com.google.zxing.BinaryBitmap
import com.google.zxing.DecodeHintType
import com.google.zxing.MultiFormatReader
import com.google.zxing.ReaderException
import com.google.zxing.PlanarYUVLuminanceSource
import com.google.zxing.common.HybridBinarizer
import java.util.concurrent.Executor

/**
 * Camera2 preview plus QR decoding with ZXing. Platform camera APIs only, so
 * the app needs no library beyond ZXing core.
 *
 * Each decoded frame's text goes to [onText] on the main thread. Repeats of
 * the previous text are dropped; the Rust scanner ignores repeated fragments
 * anyway. Nothing here interprets the text.
 *
 * When Android takes the camera away or it fails, the run ends as by [stop],
 * and [onFailed] is called on the main thread. The next [start] opens it anew.
 */
class CameraScanner(
    private val context: Context,
    private val preview: TextureView,
    private val mainExecutor: Executor,
    private val onFailed: () -> Unit,
    private val onText: (String) -> Unit,
) {
    private var thread: HandlerThread? = null
    private var handler: Handler? = null
    private var reader: ImageReader? = null
    // One token per start(); stop() clears it. A callback acts only while its
    // own run's token is current, so one queued before stop() does nothing,
    // even after a later start(): none touches a closed reader or opens a
    // camera late.
    @Volatile private var run: Run? = null

    /** What belongs to one start(). The camera thread of a run can still be at
     * work when the owner taps Start again, so it shares nothing with the next. */
    private class Run {
        /** The text this run read last. */
        var last: String? = null

        val zxing = MultiFormatReader().apply {
            setHints(
                mapOf(
                    DecodeHintType.POSSIBLE_FORMATS to listOf(BarcodeFormat.QR_CODE),
                    DecodeHintType.TRY_HARDER to true,
                )
            )
        }

        private val open = mutableListOf<AutoCloseable>()
        private var over = false

        /** Close [c] when the run ends, or now if it has ended. False if it has. */
        fun keep(c: AutoCloseable): Boolean {
            val kept = synchronized(this) { if (!over) open += c; !over }
            if (!kept) c.close()
            return kept
        }

        /** Close the camera, the last thing opened first. */
        fun end() {
            val all = synchronized(this) { over = true; open.toList().also { open.clear() } }
            all.asReversed().forEach { it.close() }
        }
    }

    /** Open the camera, after closing it if it was open. Accepts any text again. */
    fun start() {
        stop()
        val token = Run()
        run = token
        val t = HandlerThread("aegis-camera").also { it.start() }
        thread = t
        handler = Handler(t.looper)
        if (preview.isAvailable) open(token) else preview.surfaceTextureListener = object : TextureView.SurfaceTextureListener {
            override fun onSurfaceTextureAvailable(s: SurfaceTexture, w: Int, h: Int) = open(token)
            override fun onSurfaceTextureSizeChanged(s: SurfaceTexture, w: Int, h: Int) {}
            override fun onSurfaceTextureDestroyed(s: SurfaceTexture) = true
            override fun onSurfaceTextureUpdated(s: SurfaceTexture) {}
        }
    }

    fun stop() {
        val ended = run
        run = null
        ended?.end()
        val r = reader
        reader = null
        val h = handler
        // Close the reader on the camera thread, after every frame callback
        // queued before it, then let the thread finish.
        if (r != null && (h == null || !h.post { r.close() })) r.close()
        thread?.quitSafely(); thread = null; handler = null
    }

    /** End the run of [token], unless it is over already. */
    private fun fail(token: Run) = mainExecutor.execute {
        if (run === token) {
            stop()
            onFailed()
        }
    }

    /** Every camera call throws when the camera is gone, in use or switched off. */
    private fun attempt(token: Run, step: () -> Unit) {
        if (run !== token) return
        try {
            step()
        } catch (e: Exception) {
            fail(token)
        }
    }

    private fun open(token: Run) = attempt(token) { connect(token) }

    @SuppressLint("MissingPermission") // the activity checks CAMERA first
    private fun connect(token: Run) {
        val cm = context.getSystemService(CameraManager::class.java)!!
        val id = cm.cameraIdList.firstOrNull {
            cm.getCameraCharacteristics(it).get(CameraCharacteristics.LENS_FACING) == CameraCharacteristics.LENS_FACING_BACK
        } ?: cm.cameraIdList.firstOrNull() ?: return fail(token)
        val map = cm.getCameraCharacteristics(id).get(CameraCharacteristics.SCALER_STREAM_CONFIGURATION_MAP) ?: return fail(token)
        // A mid-size YUV stream: dense animated QR frames need detail, but
        // decoding every frame must keep up.
        val size = map.getOutputSizes(ImageFormat.YUV_420_888)
            .filter { it.width <= 1920 && it.height <= 1080 }
            .maxByOrNull { it.width * it.height } ?: Size(1280, 720)
        val r = ImageReader.newInstance(size.width, size.height, ImageFormat.YUV_420_888, 2)
        val h = handler
        r.setOnImageAvailableListener({ decode(it, token) }, h)
        reader = r
        cm.openCamera(id, object : CameraDevice.StateCallback() {
            override fun onOpened(d: CameraDevice) {
                if (!token.keep(d)) return
                attempt(token) { stream(d, r, size, token, h) }
            }

            override fun onDisconnected(d: CameraDevice) { d.close(); fail(token) }
            override fun onError(d: CameraDevice, error: Int) { d.close(); fail(token) }
        }, h)
    }

    private fun stream(d: CameraDevice, r: ImageReader, size: Size, token: Run, h: Handler?) {
        val tex = preview.surfaceTexture ?: return fail(token)
        tex.setDefaultBufferSize(size.width, size.height)
        val previewSurface = Surface(tex)
        val req = d.createCaptureRequest(CameraDevice.TEMPLATE_PREVIEW).apply {
            addTarget(previewSurface)
            addTarget(r.surface)
            set(CaptureRequest.CONTROL_AF_MODE, CaptureRequest.CONTROL_AF_MODE_CONTINUOUS_PICTURE)
        }
        val cfg = SessionConfiguration(
            SessionConfiguration.SESSION_REGULAR,
            listOf(OutputConfiguration(previewSurface), OutputConfiguration(r.surface)),
            { cmd -> h?.post(cmd) },
            object : CameraCaptureSession.StateCallback() {
                override fun onConfigured(s: CameraCaptureSession) {
                    if (!token.keep(s)) return
                    attempt(token) { s.setRepeatingRequest(req.build(), null, h) }
                }

                override fun onConfigureFailed(s: CameraCaptureSession) = fail(token)
            },
        )
        d.createCaptureSession(cfg)
    }

    private fun decode(r: ImageReader, token: Run) {
        if (run !== token) return
        val img = try {
            r.acquireLatestImage()
        } catch (e: IllegalStateException) {
            null // the reader was closed
        } ?: return
        try {
            val plane = img.planes[0] // luminance
            val w = img.width
            val h = img.height
            val stride = plane.rowStride
            val buf = plane.buffer
            val data = ByteArray(stride * h)
            buf.get(data, 0, minOf(data.size, buf.remaining()))
            val src = PlanarYUVLuminanceSource(data, stride, h, 0, 0, w, h, false)
            val text = try {
                token.zxing.decodeWithState(BinaryBitmap(HybridBinarizer(src))).text
            } catch (e: ReaderException) {
                null
            } finally {
                token.zxing.reset()
            }
            if (text != null && text != token.last) {
                token.last = text
                // stop() runs on the main thread, so a frame queued before it
                // is dropped here rather than reaching a closed screen.
                mainExecutor.execute { if (run === token) onText(text) }
            }
        } finally {
            img.close()
        }
    }
}
