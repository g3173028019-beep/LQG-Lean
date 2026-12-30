import Std.Tactic

/-! Independent simple branch points of the original uniform-star
metric area roots. The complex analytic monodromy and full CP even
depth path are proved separately. -/
namespace LQG.SpinFoam.UniformStarCurvatureBridge
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def disc (k t:K):K:=t^2+(4-8*k^2)*t+4

theorem discriminant_difference (k j t:K):
    disc k t-disc j t=8*(j^2-k^2)*t := by
  unfold disc; grind only

/-- Distinct true a/b ratios cannot share a discriminant root. -/
theorem separate_roots (k j t:K) (hk:0<k) (hj:k<j)
    (ha:disc k t=0) (hb:disc j t=0): False := by
  have v:=OrderedRing.mul_pos (show 0<j-k by grind) (show 0<j+k by grind)
  have pos:0<8*(j^2-k^2):=by grind only
  have h:=discriminant_difference k j t
  rw [ha,hb] at h
  by_cases ht:0<t
  · have q:=OrderedRing.mul_pos pos ht
    grind only
  · by_cases hz:t=0
    · unfold disc at ha
      grind only
    · have q:=OrderedRing.mul_pos pos (show 0< -t by grind)
      grind only

/-- The d=0 discriminant roots are simple for each actual k>1. -/
theorem derivative_square (k t:K) (h:disc k t=0):
    (2*t+4-8*k^2)^2=64*k^2*(k^2-1) := by
  unfold disc at h
  grind only

theorem simple_root (k t:K) (hk:1<k) (h:disc k t=0):
    2*t+4-8*k^2≠0 := by
  have kk:=OrderedRing.mul_pos (show 0<k by grind) (show 0<k by grind)
  have pp:=OrderedRing.mul_pos (show 0<k-1 by grind) (show 0<k+1 by grind)
  have z:=OrderedRing.mul_pos kk (show 0<k^2-1 by grind only)
  have q:=derivative_square k t h
  intro e
  rw [e] at q
  grind only

/-- At the distinct d-branch point, c=1 is a simple root in the
cosine variable. The ordinary physical base axis satisfies r^4>a^2. -/
theorem unit_cosine_derivative (r l d a b:K)
    (ha:r^2*d^2=a^2) (hb:r^2*l^2=b^2)
    (e:a^2<r^4) (b0:0≤b^2) :
    2*r^2*(d^2-l^2)-2*r^4<0 := by grind only

theorem d_branch_slope (r d:K) (hr:0<r) (hd:0<d):
    8*r^2*d>0 := by
  have rr:=OrderedRing.mul_pos hr hr
  have p:=OrderedRing.mul_pos rr hd
  grind only

#print axioms separate_roots
#print axioms simple_root
#print axioms unit_cosine_derivative
#print axioms d_branch_slope
end LQG.SpinFoam.UniformStarCurvatureBridge
