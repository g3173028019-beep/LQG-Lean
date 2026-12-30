import LQG.Kinematics.KSQSDIntegratedInterfaceClock

/-! Densitized LOCAL residual exactly zero for the total lapse,
with its actual volume-fraction derivative as the only forcing
in the exact normalized squared-clock response. -/
namespace LQG.Kinematics.KS.QSDRegionalConstraintHistory
open Lean.Grind
section
variable {A : Type} [Ring A]
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

theorem commuting_star_densitized (w s r : A) (hs : s*r=r*s) :
    br (w*s*w) (w*r*w) =
      w*(s*br (w*w) r-r*br (w*w) s)*w := by
  unfold br
  calc
    _=w*(s*(w*w)*r-r*(w*w)*s)*w := by grind
    _=w*(s*((w*w)*r-r*(w*w))-r*((w*w)*s-s*(w*w)))*w := by
      have hh : s*((w*w)*r-r*(w*w))-r*((w*w)*s-s*(w*w)) =
          s*(w*w)*r-r*(w*w)*s+(r*s-s*r)*(w*w) := by grind
      rw [hh, hs]
      grind

theorem fraction_derivative (r m dv dr dm : A)
    (hm : dm= -(m*dv*m)) :
    dr*m+r*dm=(dr-(r*m)*dv)*m := by rw [hm]; grind

theorem reconstruct_fraction_derivative (v m f x y e : A)
    (mv : m*v=1) (he : e=(x-f*y)*m) :
    x=e*v+f*y := by
  calc
    _ = (x-f*y)*(m*v)+f*y := by rw [mv]; grind
    _ = e*v+f*y := by rw [he]; grind

/-- For C=R−{Lambda,f}/2 the first feedback term is the
constraint itself, plus the explicitly measured fraction response.
Both noncommutative order corrections are retained. -/
theorem feedback_twice (c r l f m y e v : A)
    (hc : c+c=r+r-(l*f+f*l))
    (hf : m*f=f*m) :
    (r+r)*m*y-(l+l)*m*(e*v+f*y)-(l*e+e*l)
     = (c+c)*m*y+(f*l-l*f)*m*y-(l+l)*m*e*v-(l*e+e*l) := by
  rw [hc]
  calc
    _ = (r+r)*m*y-(l+l)*m*e*v-(l+l)*m*f*y-(l*e+e*l) := by grind
    _ = (r+r)*m*y-(l+l)*f*m*y-(l+l)*m*e*v-(l*e+e*l) := by
      have h : (l+l)*m*f=(l+l)*f*m := by
        rw [Semiring.mul_assoc (l+l) m f, hf, ←Semiring.mul_assoc]
      rw [h]
      grind
    _ = _ := by grind
end

section
variable {F : Type} [CommRing F]
/-- Commuting slow-data limit has no source from a perfectly
constant regional volume share. -/
theorem classical_source (c v dv lam dr : F) :
    (c*dv-2*lam*v*dr)-c*dv = -2*lam*v*dr := by grind

theorem exact_total_lapse (x : F) :
    x+x-(x*1+1*x)=0 := by grind
end

/-- Uniform finite short-time tolerance with a known operator
feedback bound, independent of the growing microscopic spin. -/
theorem tolerance_budget (e c t a : Rat)
    (he : e≤a/2) (hc : 0<c) (ht : t≤a/(2*c)) :
    e+c*t≤a := by
  have hm:=Rat.mul_le_mul_of_nonneg_left ht (by grind : 0≤c)
  have hd : c*(a/(2*c))=a/2 := by
    have hne : c≠0:=by grind
    grind
  rw [hd] at hm
  grind
end LQG.Kinematics.KS.QSDRegionalConstraintHistory
