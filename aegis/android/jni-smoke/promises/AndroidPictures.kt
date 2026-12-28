@file:Suppress("PackageDirectoryMismatch", "UNUSED_PARAMETER")

package android.media

import android.os.Handler
import android.view.Surface

/** The camera's frames. None ever comes: reading QR codes is not what is tested here. */
class ImageReader {
    val surface = Surface()
    var closed = false
        private set
    init { all += this }
    fun setOnImageAvailableListener(l: (ImageReader) -> Unit, h: Handler?) {}
    fun acquireLatestImage(): Image? = null
    fun close() { closed = true }

    companion object {
        val all = mutableListOf<ImageReader>()
        @JvmStatic fun newInstance(w: Int, h: Int, format: Int, n: Int) = ImageReader()
    }
}
