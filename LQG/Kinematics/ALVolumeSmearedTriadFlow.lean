import LQG.Kinematics.WilsonGraphFrame
/-! Independent virtual frames in a volume-integrated triad rotate every
color axis, not only its abelianized projection. For a finite mesh the
actual quaternion product has variance 1 minus a PRODUCT of scalar
norm contractions, independent of the relative color axes at the
different insertions. The ordered expansion controls the continuum
limit. -/
namespace LQG.Kinematics.VolumeSmearedTriadFlow
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[CommRing R]
def damp (r:R) (g:Spin R):Q R:=⟨g.val.s,V.scale r g.val.v⟩
def loss (r:R) (g:Spin R):R:=(1-r^2)*(g.val.v.dot g.val.v)
theorem one_mesh_cell (r:R)(g:Spin R): (damp r g).norm=1-loss r g:=by
 have h:=g.property
 dsimp [damp,loss,Q.norm,V.dot,V.scale] at *;grind
def orderedMean (r:R) : List (Spin R) → Q R
 | []=>Q.eye
 | q::xs=>(damp r q).prod (orderedMean r xs)
def retained (r:R) : List (Spin R) → R
 | []=>1
 | q::xs=>(1-loss r q)*retained r xs
def accumulated (r:R) : List (Spin R) → R
 | []=>0
 | q::xs=>loss r q+(1-loss r q)*accumulated r xs
theorem exact_product_norm (r:R)(xs:List (Spin R)):
 (orderedMean r xs).norm=retained r xs:=by
 induction xs with
 | nil=>exact Q.norm_eye
 | cons q xs ih=>simp only [orderedMean,retained,Q.norm_prod,one_mesh_cell,ih]
theorem exact_variance (r:R)(xs:List (Spin R)):
 1-(orderedMean r xs).norm=accumulated r xs:=by
 rw [exact_product_norm]
 induction xs with
 | nil=>dsimp [accumulated,retained];grind
 | cons q xs ih=>dsimp [accumulated,retained];grind
theorem variance_step (r:R)(xs:List (Spin R))(g:Spin R):
 accumulated r (g::xs)=accumulated r xs+loss r g-
    accumulated r xs*loss r g:=by dsimp [accumulated];grind

/-- Coordinate-square discrepancy of a single sharp rotation versus
the averaged step in a fixed frame, including the noncommuting
conjugations in earlier cells through the arbitrary unit vectors. -/
theorem inner_shift (r s:R)(u v:V R)(unit:u.dot u=1)(vunit:v.dot v=1):
 let p:=V.scale (r*s) u
 let q:=V.scale s v
 (p.plus q.neg).dot (p.plus q.neg) =
    s^2*((1-r)^2+2*r*(1-u.dot v)):=by
 dsimp [V.dot,V.scale,V.plus,V.neg] at *;grind
#print axioms one_mesh_cell
#print axioms exact_product_norm
#print axioms exact_variance
#print axioms inner_shift
end LQG.Kinematics.VolumeSmearedTriadFlow
