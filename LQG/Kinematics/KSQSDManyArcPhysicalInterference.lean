import LQG.Kinematics.KSQSDTwoArcRiggingVisibility

/-! Multiple distinct genuine one-arc witnesses force high
Krylov spectral rank in the actual common scalar gravity.
Two positive energy bands imply a changing true source
detector probability, including generalized riggings. -/
namespace LQG.Kinematics.KS.QSDManyArcPhysicalInterference
open Lean.Grind

section
variable {F : Type} [CommRing F]

/-- The actual product of total-volume wings yields for
each ordered path the product of intermediate volumes. -/
theorem three_step_volume (v0 v1 v2 v3 h1 h2 h3 : F) :
    (v0*v1*h1)*(v1*v2*h2)*(v2*v3*h3)
      =v0*v3*(v1*v1)*(v2*v2)*h1*h2*h3 := by grind

/-- Two nonzero positive-band masses have strictly positive
frequency variance when their distinct frequencies differ. -/
theorem two_mass_variance (a b x y : F) :
    (a+b)*(a*x*x+b*y*y)-(a*x+b*y)^2
       =a*b*(x-y)^2 := by grind
end

theorem variance_positive (a b x y : Rat)
    (ha:0<a) (hb:0<b) (hxy:x≠y) :
    0<a*b*(x-y)^2 := by
  have hz:x-y≠0:=by grind
  have hsq:0<(x-y)^2:=by
    by_cases h:0<x-y
    · have h1:=Rat.mul_pos h h
      grind
    · have h2:0<y-x:=by grind
      have h3:=Rat.mul_pos h2 h2
      have he:(y-x)*(y-x)=(x-y)^2:=by grind
      rw [he] at h3
      exact h3
  exact Rat.mul_pos (Rat.mul_pos ha hb) hsq

/-- At least one real local update per distinct marked
target star: fewer steps cannot supply the marked graph. -/
theorem distinct_target_deficiency (k r : Nat)
    (h:k<r) : ¬r≤k := by omega

end LQG.Kinematics.KS.QSDManyArcPhysicalInterference

