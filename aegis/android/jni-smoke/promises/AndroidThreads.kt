@file:Suppress("PackageDirectoryMismatch", "UNUSED_PARAMETER")

package android.os

/** Posts run at once: what CameraScanner.kt posts to its own thread only closes a reader. */
class Looper { var quit = false }

class HandlerThread(name: String) {
    val looper = Looper()
    fun start() {}
    fun quitSafely(): Boolean { looper.quit = true; return true }
}

class Handler(private val looper: Looper) {
    fun post(r: Runnable): Boolean { if (!looper.quit) r.run(); return !looper.quit }
}
