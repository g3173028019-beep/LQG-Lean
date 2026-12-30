import Std

/-! Exact finite signs and scale algebra for the negative cosmological
constant mLQC-II cyclic physical clock. Infinite-dimensional spectrum
and volume-domain equivalence appear in the companion proof. -/
namespace LQG.Phenomenology.YDMNegativeLambdaCycles
open Std Lean.Grind

def p (g c : Rat) := (1-c)*(2+g-g*c)

theorem positive_branch (g c lam : Rat) (hg : 0≤g)
    (hc : c≤1) (hl : 0<lam) :
    0 < p g c + lam := by
  have hgc := Rat.mul_nonneg hg (show 0≤1-c by grind)
  have hp := Rat.mul_nonneg (show 0≤1-c by grind) (show 0≤2+g-g*c by grind)
  unfold p; grind

theorem density_endpoints (g lam : Rat) :
    p g 1+lam=lam ∧ p g (-1)+lam=4*(1+g)+lam := by
  unfold p; constructor <;> grind

theorem relative_volumes (minimum maximum k lam T : Rat)
    (hm : minimum*minimum*(lam+T)=k*k)
    (hx : maximum*maximum*lam=k*k) :
    minimum*minimum*T=(maximum*maximum-minimum*minimum)*lam := by grind

theorem exact_period_angle (k len pi m : Rat) (h : k*len=m*pi) :
    k*(2*len)=2*m*pi := by grind

end LQG.Phenomenology.YDMNegativeLambdaCycles
#print axioms LQG.Phenomenology.YDMNegativeLambdaCycles.relative_volumes
