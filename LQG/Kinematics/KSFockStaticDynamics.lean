import Std.Tactic

/-! Exact two-level and lattice-ray certificates for a massless Weyl
field evolving on the static flat torus after a bare KS shift. -/
namespace LQG.Kinematics.KS.FockStaticDynamics
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Hamiltonian axis in the old helicity basis has entries d, w.
Only the perpendicular term mixes the old sea with its complement. -/
theorem spin_transition (c s d w : R) (hc : c^2+s^2=1)
    (hd : d^2+w^2=1) :
    c^2+(s*d)^2+(s*w)^2=1 := by grind

/-- For p=(m,0,1) the transverse determinant is nonzero at all positive
m whenever the two diagonal triads stretch x/z in different ratios. -/
theorem ray_gram (a b f g m : R) :
    ((a*m)^2+b^2)*((f*m)^2+g^2)-(a*f*m^2+b*g)^2
      =m^2*(a*g-f*b)^2 := by grind

/-- Strict positivity of A*B supplies the strict discrete convexity of
the actual torus frequencies sqrt(A*m^2+B) after rationalization. -/
theorem neighbor_radicals (a b m : R) :
    (a*(m+1)^2+b)*(a*(m-1)^2+b)-(a*m^2+b-a)^2=4*a*b := by grind

theorem second_difference_num (a b m hi lo mid : R)
    (hh : hi^2=a*(m+1)^2+b) (hl : lo^2=a*(m-1)^2+b)
    (hm : mid^2=a*m^2+b) :
    (hi+lo)^2-(2*mid)^2=2*(hi*lo-(mid^2-a)) := by grind

/-- Isotropic target and twice-stretched z source: the exact
sin² phase coefficients on two concrete, incommensurate rays. -/
theorem explicit_rays :
    (((1:Int)^2+1)*((1:Int)^2+4)-(1^2+2)^2=1) ∧
    (((2:Int)^2+1)*((2:Int)^2+4)-(2^2+2)^2=4) := by decide

end LQG.Kinematics.KS.FockStaticDynamics
