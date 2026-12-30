import LQG.Kinematics.KSQSDRegionalEuler
import LQG.Kinematics.KSQSDShapeGradientCurvature
/-! Cut compensation for actual fixed-field-time regional clock
increments; the endpoint D terms differentiate the shared square root
of the volume, not a pair of fictitious independent local clocks. -/
namespace LQG.Kinematics.KS.QSDIntegratedInterfaceClock
open Lean.Grind

section
variable {A : Type} [Ring A]
def br (x y : A) := x*y-y*x
def anti (x y : A) := x*y+y*x

theorem both_volume_wings (w s b : A) :
    br (w*s*w) b =
      br w b*s*w+w*br s b*w+w*s*br w b := by
  unfold br
  grind

theorem square_volume (w b : A) :
    br (w*w) b=anti w (br w b) := by
  unfold br anti
  grind

theorem square_frequency (k b : A) :
    br (k*k) b=anti k (br k b) := by
  unfold br anti
  grind

theorem cut_linear (k x y : A) :
    anti k (x-y)=anti k x-anti k y := by
  unfold anti
  grind

theorem corrected_sylvester (k a c y : A)
    (ha : anti k a=c+y) :
    anti k (a-y) = c+y-anti k y := by
  rw [cut_linear,ha]

theorem exact_zero_residual (k a corr err : A)
    (h : anti k a=anti k corr+err) :
    anti k (a-corr)=err := by rw [cut_linear,h]; grind
end

section
variable {F : Type} [CommRing F]
/-- Both endpoint compensation and volume normalization are fixed
by the *actual* common homogeneous clock. -/
theorem normalized_bulk_difference (v s r n sn lam : F)
    (hn : n=r*v) (hl : lam= -2*v*s) :
    -v*sn-3*n*s-2*r*lam = -v*(sn-r*s) := by
  rw [hn,hl]
  grind

/-- Two complementary finite signed history integrals add back to
the globally normalized geometric increment. -/
theorem complementary_history (br bc cr cc : F)
    (h : cr+cc=0) :
    (br-cr)+(bc-cc)=br+bc := by grind
end

/-- Exact finite integration budget for bounded corrected slopes.
The physical history is the limit of earlier/later Heisenberg
observables, not a classical resetting of the quantum state. -/
theorem accumulated_rate (f : Nat → Rat) (r d step : Rat)
    (hs : 0≤step) (he : ∀ n, (r-d)*step≤f (n+1)-f n ∧ f (n+1)-f n≤(r+d)*step) :
    ∀ n : Nat, (n:Rat)*((r-d)*step)≤f n-f 0 ∧ f n-f 0≤(n:Rat)*((r+d)*step) := by
  intro n
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have hn:=he n
    have hcast : ((n+1:Nat):Rat)=(n:Rat)+1 := by simp
    rw [hcast]
    constructor <;> grind
end LQG.Kinematics.KS.QSDIntegratedInterfaceClock
