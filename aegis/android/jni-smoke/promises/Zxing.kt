@file:Suppress("PackageDirectoryMismatch", "UNUSED_PARAMETER")

package com.google.zxing

// CameraScanner.kt names these. A test says what a frame shows.

enum class BarcodeFormat { QR_CODE }
enum class DecodeHintType { POSSIBLE_FORMATS, TRY_HARDER }
class ReaderException : Exception()
class PlanarYUVLuminanceSource(d: ByteArray, dw: Int, dh: Int, l: Int, t: Int, w: Int, h: Int, r: Boolean)
class BinaryBitmap(b: com.google.zxing.common.HybridBinarizer)
class Result(val text: String)
class MultiFormatReader {
    fun setHints(h: Map<DecodeHintType, Any>) {}
    private var busy = false
    /** Not for two threads at once: the real one keeps state while it reads. */
    fun decodeWithState(b: BinaryBitmap): Result {
        if (busy) shared = true
        busy = true
        try {
            return Result(shown ?: throw ReaderException()).also { meanwhile?.let { m -> meanwhile = null; m() } }
        } finally { busy = false }
    }
    companion object {
        /** The text of the QR code in front of the camera, and what happens on the main thread while the app reads it. */
        var shown: String? = null
        var meanwhile: (() -> Unit)? = null
        /** Whether one reader was ever used for two frames at once. */
        var shared = false
    }
    fun reset() {}
}
