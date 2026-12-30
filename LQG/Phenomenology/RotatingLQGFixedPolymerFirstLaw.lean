import Std

/-! Exact algebra of the physical horizon first-law one-form for the
published symmetric rotating LQGO (actual effective NJA metric).
Fixed polymer parameter, analytic nonclosure argument in the note. -/
namespace LQG.Phenomenology.RotatingLQGFixedPolymerFirstLaw
open Std Lean.Grind

-- h²+a²=2 M h; P_H=2 M h-q; J=M a.
theorem physical_firstlaw_numerator (h M a q dM dh : Rat)
    (hh:h*h+a*a=2*M*h) :
    (2*M*h-q)*dM-(a*a*dM+M*(h*dM+(M-h)*dh)) =
      (h*(h-M)-q)*dM+M*(h-M)*dh := by grind

theorem horizon_area_spin_difference (M h y s : Rat)
    (hrel:y*s=h) :
    y*(M*s-M)=M*(h-y) := by grind

-- Exact dimensionless curl after multiplying by h² x²/(F³ q):
-- B=(1-u)+u*x−(16/9)x².
theorem curl_numerator_rearranged (x u : Rat) :
    (1-u)+u*x-(16:Rat)/9*x*x =
    (1-u)*(1-x)+x-(16:Rat)/9*x*x := by grind

theorem curl_strict_positive (x u : Rat)
    (hx:0<x) (hhalf:x≤(1:Rat)/2) (hu:0≤u) (hu1:u≤1) :
    0<(1-u)+u*x-(16:Rat)/9*x*x := by
  have h1 : 0≤1-u := by grind
  have h2 : 0≤1-x := by grind
  have hp := OrderedRing.mul_nonneg h1 h2
  have h3 : 0<1-(16:Rat)/9*x := by grind
  have hq := OrderedRing.mul_pos hx h3
  have he : (1-u)+u*x-(16:Rat)/9*x*x =
      (1-u)*(1-x)+x*(1-(16:Rat)/9*x) := by grind
  rw [he]
  grind

-- Spin-integration candidate S=2π M y_H+f(M); its remaining mismatch,
-- after multiplying by y_H/2π, is q(16/9−1/x).
theorem residual_mismatch_numerator (h y c q M cp x xi : Rat)
    (hy:y*y=h*h-c) (hc:c=4*q/3)
    (hd:M*cp=2*c/3) (hxi:x*xi=1) :
    h*h-q*xi-y*y+M*cp/2=q*((16:Rat)/9-xi) := by grind

theorem mismatch_sign (x q : Rat)
    (hx:0<x) (hhalf:x≤(1:Rat)/2) (hq:0<q) :
    q*((16:Rat)/9*x-1)<0 := by
  have h : 0<1-(16:Rat)/9*x := by grind
  have hp:=OrderedRing.mul_pos hq h
  grind

end LQG.Phenomenology.RotatingLQGFixedPolymerFirstLaw
#print axioms LQG.Phenomenology.RotatingLQGFixedPolymerFirstLaw.physical_firstlaw_numerator
#print axioms LQG.Phenomenology.RotatingLQGFixedPolymerFirstLaw.curl_strict_positive
#print axioms LQG.Phenomenology.RotatingLQGFixedPolymerFirstLaw.residual_mismatch_numerator
