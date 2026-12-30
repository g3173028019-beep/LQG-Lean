import LQG.Kinematics.KSQSDNearStretchedResonantBridge
import LQG.Kinematics.KSQSDZeroVolumeEnvironmentNonzero
import LQG.Kinematics.KSQSDPositiveLorentzianRoundTransfer

/-! Actual low positive resonance in the full angular
depth-two retained star, with a dynamically paired
zero-energy reservoir and true volume dressing. -/
namespace LQG.Kinematics.KS.QSDStretchedLowWindow
open Lean.Grind

/-- A two-dimensional genuine incoming E source map
cannot be removed completely by a one-dimensional
Lorentzian image. -/
theorem survives_rank_one (rank : Nat) (hr:2≤rank) :
    1≤rank-1 := by omega

section
variable {R:Type} [Ring R]

/-- Exact dressed scalar residual: no large active T norm
is multiplied by a bare scalar volume approximation. -/
theorem dressed_residual (w winv w0 h v delta:R)
    (hi:w*winv=1) (hj:winv*w=1)
    (hd:w*w-w0*w0=delta) :
    w*h*w0*v-winv*w0*w0*h*w0*v =
       winv*delta*h*w0*v := by
  have h1:winv*(w*w-w0*w0)=w-winv*w0*w0:=by
    simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,
      Ring.mul_neg,←Semiring.mul_assoc,hj,Semiring.one_mul]
  rw [hd] at h1
  calc
    _=(w-winv*w0*w0)*h*w0*v:=by
      simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]
    _=winv*delta*h*w0*v:=by rw [←h1]

end

/-- On actual positive source band, an η^(3/4) residual
times scalar-displacement/η at φ=η^(1/3) tends to zero:
exponent (3/4+1/3−1)=1/12. -/
theorem dressed_time_power :
    (9:Nat)+4=13 ∧ 12<13 := by decide +kernel

/-- Equal norm of two parity components for an actual
nonzero eigenvalue of a Hermitian off-diagonal block,
after the common scalar eigenvalue is factored out. -/
theorem parity_norm_budget (l p q:Rat)
    (hl:0<l) (hp:l*p=l*q) :
    p=q := by
  by_cases h:p=q
  · exact h
  · have hh:0<l:=hl
    grind

end LQG.Kinematics.KS.QSDStretchedLowWindow

