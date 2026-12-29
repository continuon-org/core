@file:Suppress("PackageDirectoryMismatch", "UNUSED_PARAMETER")

package android.hardware.camera2

import android.hardware.camera2.params.SessionConfiguration
import android.hardware.camera2.params.StreamConfigurationMap
import android.os.Handler
import android.view.Surface

// The phone's camera, as far as CameraScanner.kt uses it. [Recovery] plays the
// system: it answers each request to open the camera, or takes it away.

class CameraManager {
    /** Every request to open the camera, oldest first. */
    val opened = mutableListOf<CameraDevice.StateCallback>()
    /** What a call to the camera throws now. */
    var refuses: Exception? = null
    val cameraIdList = arrayOf("0")
    fun getCameraCharacteristics(id: String) = CameraCharacteristics()
    fun openCamera(id: String, c: CameraDevice.StateCallback, h: Handler?) {
        refuses?.let { throw it }
        opened += c
    }
}

class CameraCharacteristics {
    class Key<T>(val value: T)
    fun <T> get(k: Key<T>): T? = k.value

    companion object {
        const val LENS_FACING_BACK = 1
        val LENS_FACING = Key(LENS_FACING_BACK)
        val SCALER_STREAM_CONFIGURATION_MAP = Key(StreamConfigurationMap())
    }
}

class CameraDevice : AutoCloseable {
    @Volatile var closed = false
        private set
    /** What the app asked of it, once it did. */
    var session: SessionConfiguration? = null
        private set
    var refuses: Exception? = null
    override fun close() { closed = true }
    fun createCaptureRequest(t: Int) = CaptureRequest.Builder()
    fun createCaptureSession(c: SessionConfiguration) { check(!closed) { "closed" }; refuses?.let { throw it }; session = c }

    abstract class StateCallback {
        abstract fun onOpened(d: CameraDevice)
        abstract fun onDisconnected(d: CameraDevice)
        abstract fun onError(d: CameraDevice, error: Int)
    }

    companion object { const val TEMPLATE_PREVIEW = 1 }
}

class CameraCaptureSession : AutoCloseable {
    private var closed = false
    var streams = false
        private set
    var refuses: Exception? = null
    @Synchronized override fun close() { closed = true; streams = false }
    @Synchronized fun setRepeatingRequest(r: CaptureRequest, c: Any?, h: Handler?): Int { check(!closed) { "closed" }; refuses?.let { throw it }; streams = true; return 1 }

    abstract class StateCallback {
        abstract fun onConfigured(s: CameraCaptureSession)
        abstract fun onConfigureFailed(s: CameraCaptureSession)
    }
}

class CaptureRequest {
    class Key<T>
    class Builder {
        fun addTarget(s: Surface) {}
        fun <T> set(k: Key<T>, v: T) {}
        fun build() = CaptureRequest()
    }

    companion object {
        const val CONTROL_AF_MODE_CONTINUOUS_PICTURE = 4
        val CONTROL_AF_MODE = Key<Int>()
    }
}
