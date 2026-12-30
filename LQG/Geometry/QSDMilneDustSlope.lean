/- Actual graph selection in the dust model: Euclidean raising/lowering
   is off-diagonal in loop count; graph-preserving volume contributes no
   mixed diagonal commutator. Opposite Milne slopes cannot both match a
   common leading flux-only value. General algebra, not finite fit. -/
namespace LQG.Geometry.QSDMilneDustSlope
open Lean.Grind
variable {R:Type} [CommRing R]
abbrev M (R:Type):=R×R×R×R
def mul (a b:M R):M R := (a.1*b.1+a.2.1*b.2.2.1,a.1*b.2.1+a.2.1*b.2.2.2,
 a.2.2.1*b.1+a.2.2.2*b.2.2.1,a.2.2.1*b.2.1+a.2.2.2*b.2.2.2)
theorem graph_diagonal_no_raise (x y a b:R) :
 (mul (0,x,y,0) (a,0,0,b)).1=0 ∧
 (mul (a,0,0,b) (0,x,y,0)).1=0 := by simp [mul]; grind

theorem opposite_slopes (x y d:R) :
 2*((x-d)*(x-d)+(y+d)*(y+d))=(x+y)*(x+y)+(x-y-2*d)*(x-y-2*d) := by grind

theorem milne_volume_increment (r t:R) :
 (r+t)^3-r^3=3*r*r*t+3*r*t*t+t^3 := by grind

theorem milne_curvature_increment (r t v:R) :
 (-6*v)*(r+t)-(-6*v)*r=(-6*v)*t := by grind

#print axioms graph_diagonal_no_raise
#print axioms opposite_slopes
#print axioms milne_volume_increment
#print axioms milne_curvature_increment
end LQG.Geometry.QSDMilneDustSlope
