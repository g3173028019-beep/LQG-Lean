import LQG.Kinematics.KSQSDZeroVolumeTransition
import LQG.Kinematics.KSQSDPositiveZeroVolumeCurrent

/-! Symbolic row-action coefficient identities for all
n=2j>=4 in the true rational near-stretched tensor basis.
The exact actual row computation is the accompanying
polynomial certificate; these are formal ring checks
of its expanded/factored polynomials, not numeric samples. -/
namespace LQG.Kinematics.KS.QSDStretchedZeroVolumeTransition
open Lean.Grind

section
variable {F : Type} [CommRing F]

theorem temporary_r2 (n:F) :
    32*n^2+16*n=16*n*(2*n+1) := by grind
theorem temporary_r4 (n:F) :
    6144*n^6+14336*n^5+11136*n^4+3264*n^3+256*n^2
      =64*n^2*(2*n+1)*(48*n^3+88*n^2+43*n+4) := by grind

theorem first_output (n:F) :
    -512*n^6-896*n^5-448*n^4-64*n^3
      = -64*n^3*(n+1)*(2*n+1)*(4*n+1) := by grind
theorem third_output (n:F) :
    1024*n^6+2816*n^5+2688*n^4+1024*n^3+128*n^2
      =128*n^2*(n+1)^2*(2*n+1)*(4*n+1) := by grind
theorem endpoint_output (n:F) :
    512*n^5+896*n^4+448*n^3+64*n^2
      =64*n^2*(n+1)*(2*n+1)*(4*n+1) := by grind

def u1 (n:F) := -64*n^3*(n+1)*(2*n+1)*(4*n+1)
def u2 (n:F) := 128*n^2*(n+1)^2*(2*n+1)*(4*n+1)
def u3 (n:F) := 64*n^2*(n+1)*(2*n+1)*(4*n+1)

/-- Physical old-spin weight of a single lowered carrier
is 1/n, so this is the highest-weight norm times n. -/
theorem highest_weight_norm (n:F) :
    2*u1 n^2+u2 n^2+2*n*u3 n^2
      =8192*n^4*(n+1)^3*(2*n+1)^2*(3*n+2)*(4*n+1)^2 := by
  unfold u1 u2 u3
  grind

/-- Actual target has two j+1/2 rays and remaining j,
coupled one-unit below maximum. This is Q_out². -/
theorem target_pole (n:F) :
    n*(n+1)^2*(3*n+2)=3*n^4+8*n^3+7*n^2+2*n := by grind
end

theorem selected_coefficient_positive (n:Nat) (h:0<n) :
    0<64*n^3*(n+1)*(2*n+1)*(4*n+1) := by
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos h)) (by omega)) (by omega)) (by omega)

end LQG.Kinematics.KS.QSDStretchedZeroVolumeTransition

