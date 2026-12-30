import Init.Grind
/-! Reflection depths for original centered spatial words on an even time
torus. Only a bond-reflection form is used. In particular this file does
not assert positivity at even temporal separation. -/
namespace LQG.Continuum.HanClosedSingletMass
open Lean Grind

theorem two_step_gram_indices (i : Nat) :
    i+(i+2)+1=2*(i+1)+1 ∧ (i+2)+(i+2)+1=2*(i+2)+1 := by omega

theorem even_mixed_index (i : Nat) :
    i+(i+1)+1=2*(i+1) := by omega

theorem reflected_middle (i H : Nat) (inside : i<H) :
    (2*i+1)+(2*(H-1-i)+1)=2*H := by omega

/-- Finite reflection forms imply the required 2x2 principal minors:
evaluating the square form at (b,-a) gives a*(ac-b²). -/
theorem minor (a b c : Rat) (pa : 0<a)
    (pos : ∀ x y : Rat, 0≤a*x^2+2*b*x*y+c*y^2) :
    b^2≤a*c := by
  have h:=pos b (-a)
  by_cases hc : b^2≤a*c
  · exact hc
  · have neg : 0<b^2-a*c := by grind
    have v:=OrderedRing.mul_pos pa neg
    grind

/-- Logconvexity of the positive odd subseries transfers to ratio
monotonicity, in division-free form. -/
theorem slope (a b c la lb : Rat) (ap : 0<a) (bp : 0<b)
    (h : b^2≤a*c) (r : a*la=b) (s : b*lb=c) : la≤lb := by
  by_cases le : la≤lb
  · exact le
  · have v:=OrderedRing.mul_pos (OrderedRing.mul_pos ap bp)
          (show 0<la-lb by grind)
    have heq1 : (a*b)*la=b^2 := by
      calc
        _ = b*(a*la) := by grind
        _ = _ := by rw [r]; grind
    have heq2 : (a*b)*lb=a*c := by
      calc
        _ = a*(b*lb) := by grind
        _ = _ := by rw [s]
    have heq3 : (a*b)*(la-lb)=b^2-a*c := by
      calc
        _ = (a*b)*la-(a*b)*lb := by grind
        _ = _ := by rw [heq1, heq2]
    rw [heq3] at v
    grind

#print axioms minor
#print axioms slope
end LQG.Continuum.HanClosedSingletMass
