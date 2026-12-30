import LQG.SpinFoam.OneRingSeamRadialThreshold
import LQG.SpinFoam.CompleteStarCapMetric
/-! The original fixed-h band, all six middle stars at one macro spin.
Complete interior radial support is an actual square-sewn finite
sum. The Legendre/crossing analytic theorem and the physical group
integral equality remain external to this finite algebra module. -/
namespace LQG.SpinFoam.UniformMiddleStarFullPropagation
open LQG.SpinFoam.OneRingSeamRadialThreshold Lean.Grind Std

theorem forced_middles (b t u:Int) (a:tri 0 t b) (c:tri 0 u b) :
    t=b ∧ u=b := by unfold tri at *; omega

theorem interior_range (b f:Int) (h:tri b f b) : 0≤f ∧ f≤2*b ∧ f%2=0 := by
  unfold tri at h; omega

theorem lift_interior (b f:Int) (hb:0≤b) (hf:0≤f)
    (hm:f≤2*b) (hp:f%2=0) : tri b f b := by unfold tri; omega

/-- Both consecutive interior star radials are genuinely independently
allowed. Every matched-side tag exists in the true angle interval. -/
theorem all_matched (a b f g:Int) (hb:0≤b) (hab:b≤2*a)
    (hf:0≤f) (hg:0≤g) (hfb:f≤2*b) (hgb:g≤2*b)
    (hfp:f%2=0) (hgp:g%2=0) : quadEqual a f g := by
  apply matched <;> omega

section Positivity
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Strict positive term in the complete radial response. The input
weights here are the actual dimension factors and squared row norms;
no positivity hypothesis on an individual signed spin-foam vertex. -/
theorem paired_term (a b c d e f g:K)
    (ha:0<a) (hb:0<b) (hc:0<c) (hd:0<d) (he:0<e) (hf:0<f) (hg:0<g) :
    0<a*b*c*d*e*f*g := by
  exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos
    (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos ha hb) hc) hd) he) hf) hg

/-- The exact elementary boost monotonicity on a compact ray direction.
The cross-ratio rigidity uses this scalar identity on every ray. -/
theorem boost_diff (x t y:K) (h:y*(1+x*t)=x+t) :
    (y-x)*(1+x*t)=t*(1-x^2) := by grind only

theorem boost_strict (x t y:K) (hx:-1<x) (hy:x<1) (ht:0<t)
    (hd:0<1+x*t) (h:y*(1+x*t)=x+t) : x<y := by
  have q:=OrderedRing.mul_pos (show 0<1-x by grind) (show 0<1+x by grind)
  have p:=OrderedRing.mul_pos ht (show 0<1-x^2 by grind only)
  have he:=boost_diff x t y h
  by_cases hh:x<y
  · exact hh
  · have l:=OrderedRing.mul_nonneg (show 0≤x-y by grind) (Preorder.le_of_lt hd)
    grind only

/-- A positive-weight closed four-ray configuration cannot close again
if three boost-axis components weakly increase and one increases strictly. -/
theorem no_second_closure (a b c d x y z w X Y Z W:K)
    (ha:0<a) (hb:0≤b) (hc:0≤c) (hd:0≤d)
    (hX:x<X) (hY:y≤Y) (hZ:z≤Z) (hW:w≤W)
    (close:a*x+b*y+c*z+d*w=0) :
    0<a*X+b*Y+c*Z+d*W := by
  have q:=OrderedRing.mul_lt_mul_of_pos_left hX ha
  have p:=OrderedRing.mul_le_mul_of_nonneg_left hY hb
  have r:=OrderedRing.mul_le_mul_of_nonneg_left hZ hc
  have s:=OrderedRing.mul_le_mul_of_nonneg_left hW hd
  grind only
end Positivity

#print axioms forced_middles
#print axioms interior_range
#print axioms all_matched
#print axioms boost_strict
#print axioms no_second_closure
end LQG.SpinFoam.UniformMiddleStarFullPropagation
