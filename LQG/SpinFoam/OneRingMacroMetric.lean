import LQG.SpinFoam.NeighborMetricObstruction

/-! The exact one-ring gluing construction uses the two independent
signed distances to the lines meeting at the opposite vertex of a
fixed regular shared triangle. The full original transfer of these
new spin colors is not asserted. -/
namespace LQG.SpinFoam.MatchedThetaLocalMetric
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Opposite signed cylinder-distance choices keep the new area
above the shared area, even for different fixed edge lengths. -/
theorem opposite_sign_area_floor (b l h s0 s1 eps : K)
    (hb:0≤b) (h01:s0≤s1)
    (he:eps^2=(l*h/2)^2+(b+s1-s0)^2) :
    b^2+(l*h/2)^2≤eps^2 := by
  have q:0≤b+s1-s0:=by grind
  have t:=OrderedRing.mul_le_mul_of_nonneg_right
    (show b≤b+s1-s0 by grind) hb
  have u:=OrderedRing.mul_le_mul_of_nonneg_left
    (show b≤b+s1-s0 by grind) q
  grind only

/-- Exact rationalization of the two positive square root branches. -/
theorem cylinder_gap_product (a z x y s0 s1 : K)
    (h0:s0^2=a^2-x*z) (h1:s1^2=a^2-y*z) :
    (s1-s0)*(s1+s0)=(x-y)*z := by
  grind only

theorem increasing_cylinder_gap
    (z1 z2 d1 d2 den1 den2 c : K)
    (hz:0≤z1) (hzz:z1≤z2) (hc:0≤c)
    (hp:0<den2) (hq:den2≤den1)
    (h1:d1*den1=c*z1) (h2:d2*den2=c*z2)
    (hd:0≤d1) :
    d1≤d2 := by
  have r1:=OrderedRing.mul_le_mul_of_nonneg_left hq hd
  have r2:=OrderedRing.mul_le_mul_of_nonneg_left hzz hc
  have r3:d1*den2≤d2*den2:=by grind
  by_cases q:d1≤d2
  · exact q
  · have t:d2<d1:=by grind
    have f:=OrderedRing.mul_lt_mul_of_pos_right t hp
    grind

/-- A genuine nonconstant interval of required new areas while
keeping all three previous face areas and the shared triangle fixed. -/
theorem positive_area_interval
    (b l h1 h2 d1 d2 eps1 eps2 : K)
    (hb:0≤b) (hd:0≤d1) (hdd:d1≤d2)
    (hh1:0≤h1) (hh2:h1<h2) (hl:0<l)
    (he1:eps1^2=(l*h1/2)^2+(b+d1)^2)
    (he2:eps2^2=(l*h2/2)^2+(b+d2)^2) :
    (l*h2/2)^2-(l*h1/2)^2≤eps2^2-eps1^2 ∧ eps1^2<eps2^2 := by
  have hsum:0≤b+d1:=by grind
  have hsum2:0≤b+d2:=by grind
  have hsum3:b+d1≤b+d2:=by grind
  have hA:=OrderedRing.mul_le_mul_of_nonneg_right hsum3 hsum
  have hB:=OrderedRing.mul_le_mul_of_nonneg_left hsum3 hsum2
  have hx:=OrderedRing.mul_lt_mul_of_pos_left hh2 hl
  have ht1:0≤l*h1:=OrderedRing.mul_nonneg (Preorder.le_of_lt hl) hh1
  have ht2:0<l*h2:=OrderedRing.mul_pos hl (show 0<h2 by grind)
  have hu:=OrderedRing.mul_lt_mul_of_pos_left hx ht2
  have hv:=OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt hx) ht1
  constructor <;> grind

/-- Positive height and fixed nonzero face area produce a
nondegenerate true tetrahedral volume at the physical scale. -/
theorem volume_interval (b h J H r s : K)
    (hb:0≤r) (hh:0≤s) (hJ:0≤J) (hH:0≤H)
    (harea:r*J≤b) (hheight:s*H≤h) :
    r*s*J*H≤b*h := by
  have p:=OrderedRing.mul_nonneg hb hJ
  have q:=OrderedRing.mul_nonneg hh hH
  have bp:0≤b:=by grind
  have h1:=OrderedRing.mul_le_mul_of_nonneg_right harea q
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left hheight bp
  grind only

#print axioms opposite_sign_area_floor
#print axioms cylinder_gap_product
#print axioms increasing_cylinder_gap
#print axioms positive_area_interval
#print axioms volume_interval
end LQG.SpinFoam.MatchedThetaLocalMetric
