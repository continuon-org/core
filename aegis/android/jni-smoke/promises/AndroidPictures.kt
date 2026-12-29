@file:Suppress("PackageDirectoryMismatch", "UNUSED_PARAMETER")

package android.media

import android.os.Handler
import android.view.Surface

/** The camera's frames. Each shows one QR code, [show]n to the app by a test. */
class ImageReader {
    val surface = Surface()
    private var seen: ((ImageReader) -> Unit)? = null
    private var next: Image? = null
    /** A frame arrives while the app looks at the camera. */
    fun show() { next = Image(); seen!!(this) }
    var closed = false
        private set
    init { all += this }
    fun setOnImageAvailableListener(l: (ImageReader) -> Unit, h: Handler?) { seen = l }
    fun acquireLatestImage(): Image? = next.also { next = null }
    fun close() { closed = true }

    companion object {
        val all = mutableListOf<ImageReader>()
        @JvmStatic fun newInstance(w: Int, h: Int, format: Int, n: Int) = ImageReader()
    }
}

class Image {
    class Plane { val rowStride = 1; val buffer: java.nio.ByteBuffer = java.nio.ByteBuffer.allocate(1) }
    val planes = arrayOf(Plane()); val width = 1; val height = 1
    fun close() {}
}
