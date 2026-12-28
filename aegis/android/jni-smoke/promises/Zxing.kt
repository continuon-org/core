@file:Suppress("PackageDirectoryMismatch", "UNUSED_PARAMETER")

package com.google.zxing

// CameraScanner.kt names these. The machine has no picture to decode, so none
// of them is ever asked for one.

enum class BarcodeFormat { QR_CODE }
enum class DecodeHintType { POSSIBLE_FORMATS, TRY_HARDER }
class ReaderException : Exception()
class PlanarYUVLuminanceSource(d: ByteArray, dw: Int, dh: Int, l: Int, t: Int, w: Int, h: Int, r: Boolean)
class BinaryBitmap(b: com.google.zxing.common.HybridBinarizer)
class Result(val text: String)
class MultiFormatReader {
    fun setHints(h: Map<DecodeHintType, Any>) {}
    fun decodeWithState(b: BinaryBitmap): Result = throw ReaderException()
    fun reset() {}
}
