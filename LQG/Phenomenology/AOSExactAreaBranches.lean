import Std

/-! Exact two-plaquette area conditions of AOS, after eliminating the
fiducial cell. Finite square and product identities only; root counts
and asymptotic expansions are in the analytic companion. -/
namespace LQG.Phenomenology.AOSExactAreaBranches
open Std Lean.Grind

theorem area_reduction (p q D S : Rat)
    (hp : p=q) (h : p*D=q*S) (hq : q≠0) : D=S := by grind

theorem transverse_area (d q d0 : Rat)
    (h : 16*d*q=d0*d0*d0) : d*q=d0^3/16 := by grind

theorem branch_quadratic (S d : Rat)
    (h : S*S+d=S) : (2*S-1)^2=1-4*d := by grind

theorem discriminant_nonnegative (S d : Rat) (h : S*S+d=S) :
    0≤1-4*d := by
  have he := branch_quadratic S d h
  by_cases hp : 0 ≤ 2*S-1
  · have hs := OrderedRing.mul_nonneg hp hp
    grind
  · have hn : 0 ≤ -(2*S-1) := by grind
    have hs := OrderedRing.mul_nonneg hn hn
    grind

/-- Exactly equal BH/WH areal radii force the transition at C=0.
The two simultaneous area constraints then force d=0. -/
theorem no_symmetric_finite_area_root (S C d : Rat)
    (hC : C=0) (hS : S*S+C*C=1)
    (hA : S*S+d=S) (hs : 0≤S) : d=0 := by
  rw [hC] at hS
  have heq : S=1 := by
    have hfac : (S-1)*(S+1)=0 := by grind
    have hne : S+1≠0 := by grind
    grind
  rw [heq] at hA
  grind

theorem central_radius_sign (q s d : Rat)
    (hs : 0<s ∧ s<1) (hq : q*q=s+d) :
    s*(s+q*q/s-(1+q*q))=d*(1-s) := by
  have hne : s≠0 := by grind
  have hd := Field.div_mul_cancel (x:=q*q) hne
  grind

end LQG.Phenomenology.AOSExactAreaBranches
#print axioms LQG.Phenomenology.AOSExactAreaBranches.branch_quadratic
#print axioms LQG.Phenomenology.AOSExactAreaBranches.no_symmetric_finite_area_root
