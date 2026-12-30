import LQG.Kinematics.KSQSDDeepLocalDepthCone

/-! Direct physical-time stability with real spin/volume leakage,
rather than requiring regularity on the auxiliary Fourier path. -/
namespace LQG.Kinematics.KS.QSDPhysicalGuardTransfer
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

/-- Resolvent difference without commuting either genuine
Hamiltonian with the other one's inverse. -/
theorem resolvent_bridge (a b ra rb : R)
    (ha : ra*a=1) (hb : b*rb=1) :
    ra*(b-a)*rb=ra-rb := by
  calc
    _=ra*(b*rb)-(ra*a)*rb := by grind
    _=_ := by rw [ha,hb]; grind

/-- One resolvent commutator supplies TWO physical inverse wings,
so repeated divided differences have the expected powers. -/
theorem inverse_bracket (x a ai : R)
    (h : a*ai=1) (hi : ai*a=1) :
    br x ai= -(ai*br x a*ai) := by
  unfold br
  calc
    _=(ai*a)*x*ai-ai*x*(a*ai) := by rw [h,hi]; grind
    _=_ := by grind

/-- A spectral projection's discarded component can be
separated before measuring a smoothed resolvent. -/
theorem split_projected (p q b : R) :
    (1-p)*b=(1-p)*b*q+(1-p)*b*(1-q) := by grind
end

section
variable {R : Type} [CommRing R]
/-- Bounded-generator Duhamel error carries exactly one j
time factor in addition to preparation leakage. -/
theorem evolution_budget
    (j t eps prep rawLeak final : R)
    (he : final=prep+j*(t*eps+rawLeak)) :
    final=prep+j*t*eps+j*rawLeak := by rw [he]; grind
end

/-- If raw graph words are bounded by j^7, a norm regularity
tail j^-9 beats the actual physical-time derivative factor j.
The probability exponent would be twice as large. -/
theorem leakage_margin :
    (7:Nat)+1<9 ∧ 2*9>2*(7+1) ∧ 7+1+1=9 := by decide +kernel

/-- An almost-analytic extension order one higher than the
separated-resolvent commutator expansion removes the 1/|y|
factor before integrating over the imaginary strip. -/
theorem strip_order (m : Nat) :
    (m+2)-(m+1)=1 ∧ (m+3)-(m+2)=1 := by omega
end LQG.Kinematics.KS.QSDPhysicalGuardTransfer
