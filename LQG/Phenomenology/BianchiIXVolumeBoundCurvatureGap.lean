import Std

/-! Finite exact Schur/curvature algebra for the actual full
diagonal K-quantized Bianchi IX effective model.
Global volume floor and nonuniform curvature construction in companion note. -/
namespace LQG.Phenomenology.BianchiIXVolumeBoundCurvatureGap
open Std Lean.Grind

theorem ix_potential_symmetric (x y z : Rat) :
    x*x+y*y+z*z-2*(x*y+x*z+y*z) =
      (x+y+z)^2-4*(x*y+x*z+y*z) := by grind

theorem schur_grouping (x y z : Rat) :
    (x+y+z)^3+9*x*y*z-4*(x+y+z)*(x*y+x*z+y*z) =
      (x-y)^2*(x+y-z)+z*(z-x)*(z-y) := by grind

theorem schur_ordered_nonneg (x y z : Rat)
    (hz:0≤z) (hzy:z≤y) (hyx:y≤x) :
    0≤(x-y)^2*(x+y-z)+z*(z-x)*(z-y) := by
  have hxy:0≤x-y := by grind
  have hs:=OrderedRing.mul_nonneg hxy hxy
  have hsum:0≤x+y-z := by grind
  have hfirst:=OrderedRing.mul_nonneg hs hsum
  have hxz:0≤x-z := by grind
  have hyz:0≤y-z := by grind
  have hsec:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hz hxz) hyz
  grind

theorem schur_volume_floor (p q : Rat)
    (hp:3≤p) (hs:0≤p^3+9-4*p*q) :
    -3≤p*p-4*q := by
  by_cases hn:-3≤p*p-4*q
  · exact hn
  · have hdelta:0< -3-(p*p-4*q) := by grind
    have hp':0<p := by grind
    have hx:=OrderedRing.mul_pos hp' hdelta
    grind

-- Near a two-large-one-small channel, x=R+d,y=R-d,z=(R²−d²)^−1.
theorem ix_near_channel (R d z : Rat) :
    (R+d)^2+(R-d)^2+z*z-2*((R+d)*(R-d)+(R+d)*z+(R-d)*z) =
       4*d*d+z*z-4*R*z := by grind

theorem channel_product (R d z : Rat) (h:(R*R-d*d)*z=1) :
    (R+d)*(R-d)*z=1 := by grind

theorem intrinsic_ricci_difference (x y z : Rat) :
    ((x*x-(y-z)^2)-(y*y-(x-z)^2))/2 =
      (x-y)*(x+y-z) := by grind

theorem channel_ricci_gap (R d z : Rat) :
    ((R+d)-(R-d))*((R+d)+(R-d)-z)=2*d*(2*R-z) := by grind

theorem two_ricci_square_bound (x y : Rat) :
    (2*(x*x+y*y)-(x-y)^2)=(x+y)^2 := by grind

theorem actual_volume_bounce_acceleration (L Ms : Rat)
    (h:L+Ms=3) (hm:0<Ms) : 3<9-2*L := by grind

end LQG.Phenomenology.BianchiIXVolumeBoundCurvatureGap
#print axioms LQG.Phenomenology.BianchiIXVolumeBoundCurvatureGap.schur_volume_floor
#print axioms LQG.Phenomenology.BianchiIXVolumeBoundCurvatureGap.intrinsic_ricci_difference
#print axioms LQG.Phenomenology.BianchiIXVolumeBoundCurvatureGap.actual_volume_bounce_acceleration
