/- Scalar special-loop phases induce a fixed-area face-vector variation.
   Exact local disphenoid metric, rank-one log-volume/angle response and
   the incompatible isotropic target residual. -/
namespace LQG.Geometry.QSDScalarLoopShapeRank
open Lean.Grind
variable {R:Type} [CommRing R]
abbrev V (R:Type):=R×R×R
def dot (u v:V R):R:=u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def cross (u v:V R):V R:=(u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
theorem tangent_fixed_area (u v:V R) : dot u (cross u v)=0 ∧ dot v (cross u v)=0 := by
 simp [dot,cross]
 grind

def a:V Int:=(2,2,1)
def b:V Int:=(2,-2,-1)
def c:V Int:=(-2,2,-1)
def d:V Int:=(-2,-2,1)
theorem actual_unchanged_angle_coefficient :
 dot a b=(-1) ∧ dot a c=(-1) ∧ dot a d=(-7) ∧
 dot d (cross a b)=(-16) ∧ dot b (cross c d)=(-16) := by decide +kernel
-- Unit normals: x=y=-1/9,z=-7/9 and δx+δy+δz=0.
-- Gram det D=256/729, its derivative is (32δx+32δy+128δz)/81.
theorem gram_value : 729+2*((-1:Int)*(-1)*(-7))-9*(1+1+49)=256 := by decide +kernel
theorem gram_tangent (dx dy dz:R) (h:dx+dy+dz=0) :
 32*dx+32*dy+128*dz=96*dz := by grind
-- δ log(V)=(1/4)δD/D=27/32 δz; in local scaled proper time
-- response slope relation squared coefficient is 32/9.
theorem ratio_squared : (8:Int)^2=2*32 ∧ (3:Int)^2=9 := by decide +kernel
-- For target log-volume speed D and zero angle speed, the rank-one
-- actual relation y²=(32/9)x² implies Euclidean squared error ≥32D²/41.
theorem rank_residual (x D : R) :
 41*(9*(x-D)*(x-D)+32*x*x)=(41*x-9*D)*(41*x-9*D)+288*D*D := by grind

#print axioms tangent_fixed_area
#print axioms actual_unchanged_angle_coefficient
#print axioms gram_value
#print axioms gram_tangent
#print axioms ratio_squared
#print axioms rank_residual
end LQG.Geometry.QSDScalarLoopShapeRank
