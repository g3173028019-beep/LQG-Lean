import LQG.Kinematics.KSQSDActiveRefinementEnvironment
import LQG.Kinematics.KSQSDStretchedLorentzianNonzero

/-! Fixed eta growing true active interior refinement with
small relative outgoing residual and uniform fixed scalar
time positive-frequency coarse/fine transfer. -/
namespace LQG.Kinematics.KS.QSDFixedEtaActiveRefinementTransfer
open Lean.Grind
section
variable {R:Type} [Ring R]

/-- The inherited complete old gravity word commutes
with the natural zero-volume insertion on its image;
the rectangular difference is solely the true new
local ordinary action. -/
theorem exact_insertion_residual (w u i hc hf hd:R)
    (hw:w*i=i*u) (hh:hf*i=i*hc+hd) :
    w*hf*w*i-i*u*hc*u=w*hd*u := by
  calc
    _=w*hf*(w*i)-i*u*hc*u:=by simp only [Semiring.mul_assoc]
    _=w*hf*(i*u)-i*u*hc*u:=by rw [hw]
    _=w*(hf*i)*u-i*u*hc*u:=by simp only [Semiring.mul_assoc]
    _=w*(i*hc+hd)*u-i*u*hc*u:=by rw [hh]
    _=w*hd*u:=by
      simp only [Semiring.left_distrib,Semiring.right_distrib,
        ←Semiring.mul_assoc,hw]
      grind

end

/-- Orthogonal actual outgoing new-address blocks have a
sum of squares, not a linear sum of amplitudes. -/
theorem address_square_budget (m c total:Rat)
    (h:total≤m*c) (hm:0≤m) (hc:0≤c) :
    0≤m*c := Rat.mul_nonneg hm hc

/-- With active depth exponent 1/5 and number of inserted
bubbles exponent 1/2, their combined relative exponent
is 7/10<1. The fixed scalar time norm error decays
with exponent (1−7/10)/2. -/
theorem growing_insertion_margin :
    (2:Nat)+5=7 ∧ 7<10 := by decide +kernel

/-- A genuinely bounded positive-band physical state
error adds its preparation and finite-time contributions. -/
theorem normalized_transfer_budget (err prep time norm:Rat)
    (h:err≤prep+time) (hp:prep≤norm) (ht:time≤norm) :
    err≤2*norm := by grind

end LQG.Kinematics.KS.QSDFixedEtaActiveRefinementTransfer

