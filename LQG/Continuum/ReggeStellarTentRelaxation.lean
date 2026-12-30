import Init.Grind
/-! Exact reflection-orbit Hessians of the timelike octahedral tent,
independently assembled from 8/16 original 4-dimensional Grams. -/
namespace LQG.Continuum.ReggeStellarTentRelaxation
open Lean Grind

theorem fine_nonsingular (w x y z : Rat) (T : x+y+z=0)
    (X : 32*w+15*(y+z)=0) (Y : 32*w+15*(x+z)=0)
    (Z : 32*w+15*(x+y)=0) : w=0 ∧ x=0 ∧ y=0 ∧ z=0 := by grind

/-- For any two-component trace-free anisotropy with outer ring rods
held fixed, all four independent symmetric fine rows fix the solution. -/
theorem corrected_radial_solution (w x y z a b c : Rat)
    (tr : a+b+c=0) (T : x+y+z=0)
    (X : 32*w+15*(y+z)=16*(b+c))
    (Y : 32*w+15*(x+z)=16*(a+c))
    (Z : 32*w+15*(x+y)=16*(a+b)) :
    w=0 ∧ 15*x=16*a ∧ 15*y=16*b ∧ 15*z=16*c := by grind

/-- The copied central midpoint lengths change by a,b,c; the corrected
ones differ by (a,b,c)/15. H acts by 15/2 on this subspace. -/
theorem on_shell_gain (a b c : Rat) (tr : a+b+c=0) :
    60*((15/2:Rat)*(a*b+b*c+c*a)/15^2)
      = -(a^2+b^2+c^2) := by grind

theorem no_flat_shear (x y z t a b c : Rat)
    (xy : x+y=2) (xz : x+z=2) (yz : y+z=2)
    (rx : x=a-t) (ry : y=b-t) (rz : z=c-t) : a=b ∧ b=c := by grind

#print axioms corrected_radial_solution
#print axioms on_shell_gain
end LQG.Continuum.ReggeStellarTentRelaxation
