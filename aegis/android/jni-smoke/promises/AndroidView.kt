@file:Suppress("PackageDirectoryMismatch", "UNUSED_PARAMETER")

package android.view

import android.graphics.SurfaceTexture

class Surface() { constructor(t: SurfaceTexture) : this() }

/** The preview on the scan screen. */
class TextureView {
    var surfaceTexture: SurfaceTexture? = null
    val isAvailable get() = surfaceTexture != null
    var surfaceTextureListener: SurfaceTextureListener? = null

    interface SurfaceTextureListener {
        fun onSurfaceTextureAvailable(s: SurfaceTexture, w: Int, h: Int)
        fun onSurfaceTextureSizeChanged(s: SurfaceTexture, w: Int, h: Int)
        fun onSurfaceTextureDestroyed(s: SurfaceTexture): Boolean
        fun onSurfaceTextureUpdated(s: SurfaceTexture)
    }
}
