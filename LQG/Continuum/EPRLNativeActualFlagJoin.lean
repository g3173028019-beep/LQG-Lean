import LQG.Continuum.EPRLNativeActualLocalMetricKernel
import LQG.Continuum.EPRLNativeGlobalAction

namespace LQG.Continuum.EPRLNativeSewnIncidence
open EPRLNativeFullChart
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- The original shared-action flag enumeration is exactly the
physical 24 basepoint flags used by the concrete native metric
readout, not the other translated hinge-star copies. -/
theorem actual_native_flag_join : ∀ f:Fin 24,actualFlag f=nativeFlagOf f := by decide +kernel

#print axioms actual_native_flag_join
end LQG.Continuum.EPRLNativeSewnIncidence
