import Init.Grind
/-! Real physical-time clocked tetrahedral cavity. Geometry is evaluated
from actual four-simplex Grams in continuum-regge-realtime-cavity.py. -/
namespace LQG.Continuum.ReggeRealtimeBipyramid
open Lean Grind
variable {R : Type} [CommRing R]

theorem raw_diagonal_elimination (G x y b : R) (stationary : 2*b=x+y) :
  2*G*((x-b)^2+(b-y)^2)=G*(y-x)^2 := by grind

/-- Power of the remaining ring vertex w.r.t. the circumsphere of AB C_i C_j.
Here a is the cap height and s the circumcentre's radial coordinate. -/
theorem empty_sphere_power (a s : R) (cc : s=1-a^2) :
  (1+s)^2-(a^2+s^2)=3*(1-a^2) := by grind

theorem concyclic_kinetic_factor (l U K : R) (axis : 16*K=3*U*l*(4-l^2)) :
  16*K=3*U*l*(2-l)*(2+l) := by grind

/-- Difference analogue of (t cos wt)''+w²t cos wt=-2w sin wt. -/
theorem exact_secular_drive (j c s C S Cp Cm : R)
    (h1 : Cp=c*C-s*S) (h2 : Cm=c*C+s*S) :
  (j+1)*Cp-2*c*j*C+(j-1)*Cm= -2*s*S := by grind

/-- Arbitrary-seed uniqueness, so a trial particular solution plus the
two homogeneous initial values equals the actual driven field. -/
theorem recurrence_unique (c : R) (f g force : Nat→R)
    (ha : f 0=g 0) (hb : f 1=g 1)
    (hf : ∀ n, f (n+2)=2*c*f (n+1)-f n+force n)
    (hg : ∀ n, g (n+2)=2*c*g (n+1)-g n+force n) :
    (n:Nat)→f n=g n
| 0 => ha
| 1 => hb
| n+2 => by
  rw [hf,hg,recurrence_unique c f g force ha hb hf hg (n+1),
            recurrence_unique c f g force ha hb hf hg n]

#print axioms recurrence_unique
end LQG.Continuum.ReggeRealtimeBipyramid
