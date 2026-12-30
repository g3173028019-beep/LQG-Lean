import Std.Tactic
/-! Exact link-length invariance and interior-foot barycentrics for
the original two-modulus regular star family. The companion compares
the already positive full unmeasured curvature flip with every
length-consistent history on that fixed strip. -/
namespace LQG.SpinFoam.UniformStarMetricHistory
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Common nonmatching edge mean is a+c/a in the actual squared
half-axis coordinate a=l²; c=b²+(ld)². -/
theorem edge_mean_difference (a e c:K):
    e*(a^2+c)-a*(e^2+c)=(a-e)*(a*e-c) := by grind only

theorem thin_axis_unique (a e c:K) (ha:0<a) (he:0<e)
    (h1:a^2<c) (h2:e^2<c)
    (h:e*(a^2+c)=a*(e^2+c)): a=e := by
  have hd:=edge_mean_difference a e c
  by_cases q:a<e
  · have p:=OrderedRing.mul_lt_mul_of_pos_left q he
    have n:0<c-a*e:=by grind
    have pp:=OrderedRing.mul_pos (show 0<e-a by grind) n
    grind
  · by_cases q':e<a
    · have p:=OrderedRing.mul_lt_mul_of_pos_left q' ha
      have n:0<c-a*e:=by grind
      have pp:=OrderedRing.mul_pos (show 0<a-e by grind) n
      grind
    · grind

/-- Equator triangle area squared from its actual median and
half-chord coordinates. x=X², y=Y². -/
theorem foot_det (x y l d:K):
    (x+l^2)*(y+d^2)-(l*d)^2=(x+l^2)*y+x*d^2 := by grind only

theorem middle_foot_numerator (x y l d:K):
    ((x+l^2)*y+x*d^2)-2*l^2*y=(x-l^2)*y+x*d^2 := by grind only

theorem middle_foot_positive (x y l d:K)
    (hx:l^2<x) (hy:0<y) (hxx:0≤x) (hdd:0≤d^2):
    0<((x+l^2)*y+x*d^2)-2*l^2*y := by
  have p:=OrderedRing.mul_pos (show 0<x-l^2 by grind) hy
  have q:=OrderedRing.mul_nonneg hxx hdd
  have h:=middle_foot_numerator x y l d
  grind

theorem outer_foot_positive (x y l d:K)
    (hx:0≤x) (hy:0<y) (hl:0<l) (hd:0≤d):
    0<l^2*y+l*d*x := by
  have q:=OrderedRing.mul_pos hl hl
  have p:=OrderedRing.mul_pos q hy
  have q' := OrderedRing.mul_nonneg (show 0≤l by grind) hd
  have p' := OrderedRing.mul_nonneg q' hx
  grind

#print axioms edge_mean_difference
#print axioms thin_axis_unique
#print axioms foot_det
#print axioms middle_foot_positive
#print axioms outer_foot_positive
end LQG.SpinFoam.UniformStarMetricHistory
