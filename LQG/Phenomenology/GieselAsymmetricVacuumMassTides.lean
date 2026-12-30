import Std

/-! Exact finite coefficient audit of the actual original asymmetric
class II∩III vacuum solution and signed curvature singularity. -/
namespace LQG.Phenomenology.GieselAsymmetricVacuumMassTides
open Std Lean.Grind

theorem mass_denominator_factor (a g h : Rat) :
    36*h-16*a*a*g^4=2*(18*h-8*a*a*g^4) := by grind

theorem bounce_mass_denominator (a g h : Rat)
    (hh : 9*h=4*a*a*g*g*(1+2*g*g)) :
    18*h-8*a*a*g^4=8*a*a*g*g*(1+g*g) ∧
    4*a*a*g*g+9*h=8*a*a*g*g*(1+g*g) := by grind

theorem curvature_signed_numerator (g : Rat) :
    (1+2*g*g)-(1+3*g*g)= -g*g := by grind

theorem opposite_sign_same_square (g : Rat) :
    (-g)*(-g)=g*g := by grind

theorem classical_mass_limit :
    (81/18:Rat)=9/2 ∧ (81/36:Rat)=9/4 ∧
    (9/2:Rat)=2*(9/4:Rat) := by decide +kernel

theorem tidal_power_conversion :
    (2:Rat)*(1/2)=1 := by decide +kernel

end LQG.Phenomenology.GieselAsymmetricVacuumMassTides
#print axioms LQG.Phenomenology.GieselAsymmetricVacuumMassTides.bounce_mass_denominator
