import Std

/-! Universal ordered-field version of the true KSW exterior Hardy
polynomial and physical coupling lower bound. No numerical samples. -/
namespace LQG.Phenomenology.KSWOrderedFieldHardyBound
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def G (x a:R) : R := x^6-4*x^5+6*x^4-a*(26*x*x-48*x+27)/2

theorem G_ext_identity (x:R) :
    G x (27/16)=(2*x-3)^3*(4*x^3+2*x*x+6*x+27)/32 := by
  unfold G
  grind

theorem G_ext_nonnegative (x:R) (hx:(3:R)/2≤x) :
    0≤ G x (27/16) := by
  have hn:0≤2*x-3 := by grind
  have hs:=OrderedRing.mul_nonneg hn hn
  have ht:=OrderedRing.mul_nonneg hs hn
  have hc : 0≤(2*x-3)^3 := by grind
  have hx0 : 0≤x := by grind
  have hx2 := OrderedRing.mul_nonneg hx0 hx0
  have hx3 := OrderedRing.mul_nonneg hx2 hx0
  have hp:0≤4*x^3+2*x*x+6*x+27 := by grind
  have hprod:=OrderedRing.mul_nonneg hc hp
  have hinv:0≤(1:R)/32 := by grind
  have htotal:=OrderedRing.mul_nonneg hprod hinv
  rw [G_ext_identity]
  grind

theorem G_hardy_gap (x a:R)
    (hx:(3:R)/2≤x) (ha:a≤(27:R)/16) :
    13*((27:R)/16-a)*(x-3/2)^2≤G x a := by
  have hExt:=G_ext_nonnegative x hx
  have hs:0≤x-3/2 := by grind
  have hgap:0≤(27:R)/16-a := by grind
  have hrest:0≤30*(x-3/2)+27/2 := by grind
  have hprod:=OrderedRing.mul_nonneg hgap hrest
  have he : G x a-G x (27/16)-
      13*((27:R)/16-a)*(x-3/2)^2 =
      ((27:R)/16-a)*(30*(x-3/2)+27/2)/2 := by
    unfold G
    grind
  have hpos : 0≤((27:R)/16-a)*(30*(x-3/2)+27/2)/2 := by
    have hq:0≤(1:R)/2 := by grind
    have hp:=OrderedRing.mul_nonneg hprod hq
    grind
  grind

/-- Actual p=x²−2x+a/x², p' and Hardy f=(x−3/2)^(-1/2)
after denominator clearing. The full exterior comparison is exact. -/
theorem actual_hardy_numerator
    (x a p dp:R)
    (hp:x*x*p=x^4-2*x^3+a)
    (hd:x^3*dp=2*x^4-2*x^3-2*a) :
    2*(x-3/2)*x^4*dp-3*x^4*p-6*a*(x-3/2)^2=G x a := by
  unfold G
  have hp4 : x^4*p=x*x*(x^4-2*x^3+a) := by grind
  have hd4 : x^4*dp=x*(2*x^4-2*x^3-2*a) := by grind
  grind

private theorem expandV (x a V:R) : 4*(x-3/2)^2*(x^4*V-3*a/2)=x^4*(4*(x-3/2)^2*V)-6*a*(x-3/2)^2 := by grind
private theorem expandPD (x a p dp:R) : x^4*(2*(x-3/2)*dp-3*p)-6*a*(x-3/2)^2=2*(x-3/2)*x^4*dp-3*x^4*p-6*a*(x-3/2)^2 := by grind
private theorem expandGap (x a V:R) : 4*(x-3/2)^2*(3*a/2+13*((27:R)/16-a)/4-x^4*V)=13*((27:R)/16-a)*(x-3/2)^2-4*(x-3/2)^2*(x^4*V-3*a/2) := by grind

theorem physical_hardy_lower
    (x a p dp V:R) (hx:(3:R)/2<x) (ha:a≤(27:R)/16)
    (hp:x*x*p=x^4-2*x^3+a) (hd:x^3*dp=2*x^4-2*x^3-2*a)
    (hV:4*(x-3/2)^2*V=2*(x-3/2)*dp-3*p) :
    x^4*V≥3*a/2+13*((27:R)/16-a)/4 := by
  have hnum:=actual_hardy_numerator x a p dp hp hd
  have hg:=G_hardy_gap x a (show (3:R)/2≤x by grind) ha
  have hs:0<x-3/2 := by grind
  have hsq:=OrderedRing.mul_pos hs hs
  have hfac:0<4*(x-3/2)^2 := by
    have hfour:0<(4:R) := by grind
    have hm:=OrderedRing.mul_pos hfour hsq
    grind
  have he : 4*(x-3/2)^2*(x^4*V-3*a/2)=G x a := calc
    _ = x^4*(4*(x-3/2)^2*V)-6*a*(x-3/2)^2 := expandV x a V
    _ = x^4*(2*(x-3/2)*dp-3*p)-6*a*(x-3/2)^2 := by rw [hV]
    _ = _ := (expandPD x a p dp).trans hnum
  by_cases hgood:x^4*V≥3*a/2+13*((27:R)/16-a)/4
  · exact hgood
  · have hdif:0<3*a/2+13*((27:R)/16-a)/4-x^4*V := by grind
    have hm:=OrderedRing.mul_pos hfac hdif
    rw [expandGap x a V, he] at hm
    clear hnum hp hd hV he hdif hfac hsq hs hgood hx ha
    grind

/-- The actual angular-plus-curvature wave potential is nonnegative
after the ground-state Hardy transformation under the full threshold
condition and horizon weight comparison. -/
theorem physical_coupling_threshold
    (x alpha V L xi:R)
    (hx:0<x) (hL:0≤L)
    (hW:3*alpha≤x^4)
    (hV:x^4*V≥3*alpha/2+13*((27:R)/16-alpha)/4)
    (ht:6*alpha*xi≤3*alpha/2+3*L*alpha+13*((27:R)/16-alpha)/4) :
    0≤x^4*(V+L)-6*alpha*xi := by
  have hp:=OrderedRing.mul_le_mul_of_nonneg_right hW hL
  grind

end LQG.Phenomenology.KSWOrderedFieldHardyBound
#print axioms LQG.Phenomenology.KSWOrderedFieldHardyBound.G_hardy_gap
#print axioms LQG.Phenomenology.KSWOrderedFieldHardyBound.physical_hardy_lower
#print axioms LQG.Phenomenology.KSWOrderedFieldHardyBound.physical_coupling_threshold
