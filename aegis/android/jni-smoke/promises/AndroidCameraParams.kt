@file:Suppress("PackageDirectoryMismatch", "UNUSED_PARAMETER")

package android.hardware.camera2.params

import android.hardware.camera2.CameraCaptureSession
import android.util.Size
import android.view.Surface
import java.util.concurrent.Executor

class StreamConfigurationMap { fun getOutputSizes(format: Int) = arrayOf(Size(1920, 1080)) }

class OutputConfiguration(s: Surface)

class SessionConfiguration(type: Int, outputs: List<OutputConfiguration>, on: Executor, val callback: CameraCaptureSession.StateCallback) {
    companion object { const val SESSION_REGULAR = 0 }
}
