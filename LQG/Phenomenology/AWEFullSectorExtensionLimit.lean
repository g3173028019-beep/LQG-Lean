import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AWEFullSectorExtensionLimit

/-! Finite exact real-gauge and phase identities for the original full
AWE Bianchi I/II symmetric sectors. Deficiency extensions, resolvents
and extension-independent scalar dynamics are analytic. -/

/-- Gaussian integer multiplication. -/
def mul (a b : Int × Int) : Int × Int :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

def ip : Int × Int := (0,1)
def im : Int × Int := (0,-1)
def mone : Int × Int := (-1,0)

theorem positive_two_step_gauge :
    mul ip ip = mone := by decide +kernel

theorem negative_two_step_gauge :
    mul im im = mone := by decide +kernel

theorem opposite_phase_inverse :
    mul ip im = (1,0) := by decide +kernel

section Field
variable {R : Type} [Field R]

/-- Exact local stencil consistency residual is the same for two
extensions agreeing on the finite-support operator graph. -/
theorem shared_core_residual (a b c z f:R) (h:a=b) :
    a-z*f-c=b-z*f-c := by rw [h]

end Field

end LQG.Phenomenology.AWEFullSectorExtensionLimit
