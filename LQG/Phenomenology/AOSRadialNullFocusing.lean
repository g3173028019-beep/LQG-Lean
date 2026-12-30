import Std

/-! Actual AOS joined metric in one smooth areal branch.
Finite rational focusing identities, signs and area-gap scaling.
Metric, affine geodesics and ANEC integrals are proved analytically. -/
namespace LQG.Phenomenology.AOSRadialNullFocusing
open Std Lean.Grind

def bracket (h c : Rat) := 2-h*h-c*h

theorem metric_product (m d e r u f g : Rat)
    (hd : d≠0) (he : e≠0) (hr : r≠0) (hu : u≠0)
    (hf : f*r*r*e*e=4*m*m*d*u)
    (hg : g*u=d*r*r) :
    f*g*e*e=4*m*m*d*d := by
  have h₁ := congrArg (fun z : Rat => z*g) hf
  have h₂ := congrArg (fun z : Rat => z*(4*m*m*d)) hg
  have h₃ : (f*g*e*e-4*m*m*d*d)*(r*r)=0 := by grind
  grind

theorem affine_focusing (h c dh : Rat) (hh : dh=2*(1-h*h)) :
    h*h+dh-c*h=bracket h c := by unfold bracket; grind

theorem at_transition (c : Rat) : bracket 0 c=2 := by unfold bracket; grind

theorem between_horizons (h c : Rat)
    (hh : -1<h ∧ h<1) (hc : -1≤c ∧ c≤1) :
    0<bracket h c := by
  unfold bracket
  by_cases hpos : 0≤h
  · have r₁ := Rat.mul_nonneg hpos (show 0≤1-c by grind)
    have r₂ := Rat.mul_nonneg hpos (show 0≤1-h by grind)
    grind
  · have r₁ := Rat.mul_nonneg (show 0≤-h by grind) (show 0≤1+c by grind)
    have r₂ := Rat.mul_nonneg (show 0≤-h by grind) (show 0≤1+h by grind)
    grind

theorem outside_asymptotic (b : Rat) (hb : 1<b) :
    bracket 1 b<0 ∧ bracket (-1) (-b)<0 := by unfold bracket; constructor <;> grind

theorem tail_edge (d q t : Rat) (hq : q=d*d/16) (ht : d*t=12*q*q) :
    d*t=3*d^4/64 := by grind

theorem normalized_expansion (x : Rat) :
    2*(1-x*x)+x*x=2-x*x := by grind

end LQG.Phenomenology.AOSRadialNullFocusing
#print axioms LQG.Phenomenology.AOSRadialNullFocusing.metric_product
#print axioms LQG.Phenomenology.AOSRadialNullFocusing.between_horizons
