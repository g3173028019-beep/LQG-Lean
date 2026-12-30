import LQG.Kinematics.ALGaussBridgeConsistency
/-! Static spin-one impurity ON the geodesic between two fundamental
sources. The true directed open Wilson line carries an adjoint
matrix insertion. Bending it infinitesimally splits the analytic
germ heat by one half, although the extra metric length vanishes. -/
namespace LQG.Kinematics.ChargedImpurity
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.BarbellRigidity (X Y Z qadd adjoint_second)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def axis (n:V R):Q R:=⟨0,n⟩
def insert (l r:Q R)(n:V R):Q R:=(l.prod (axis n)).prod r
/-- The actual color response is a vector under one common vertex
rotation, not two unrelated endpoint scalars. -/
theorem covariance (l r:Q R)(h:Spin R)(n:V R):
 ((l.prod h.val.bar).prod (axis n)).prod (h.val.prod r)=
 (l.prod ((h.val.bar.prod (axis n)).prod h.val)).prod r:=by
 simp only [Q.prod_assoc]
theorem nonzero_insertion (l r:Spin R)(n:V R)(h:n.dot n=1):(insert l.val r.val n).norm=1:=by
 rw [insert,Q.norm_prod,Q.norm_prod,l.property,r.property]
 dsimp [axis,Q.norm];grind
def twice (e:V R)(q:Q R):Q R:=(LQG.Kinematics.RankTwoElectric.gen e).prod
 ((LQG.Kinematics.RankTwoElectric.gen e).prod q)
def right2 (q:Q R)(e:V R):Q R:=(q.prod (LQG.Kinematics.RankTwoElectric.gen e)).prod
 (LQG.Kinematics.RankTwoElectric.gen e)
theorem right_fundamental (q:Q R):
 qadd (qadd (right2 q X) (right2 q Y)) (right2 q Z)=
 LQG.Kinematics.BarbellRigidity.qsmul (-(3/4:R)) q:=by
 apply Q.ext <;>dsimp [qadd,right2,LQG.Kinematics.RankTwoElectric.gen,
 LQG.Kinematics.BarbellRigidity.qsmul,X,Y,Z,Q.prod,V.plus,V.dot,V.cross,V.scale] <;>grind
theorem straight_cost (u:V R):
 ((X.cross (X.cross u)).plus (Y.cross (Y.cross u))).plus (Z.cross (Z.cross u))=V.scale (-2) u:=
 adjoint_second u
def energy (a b length germ:R):R:=a*(3/4)*length+b*germ
theorem straight_gap (a b L:R):energy a b L (7/2)-energy a b L 3=b/2:=by
 dsimp [energy];grind
theorem bent_excess (a b L δ:R):energy a b (L+δ) 3-energy a b L 3=(3/4)*a*δ:=by
 dsimp [energy];grind
/-- The joint lower bound can be an eigenvalue only if both
nonnegative summands are minimized. -/
theorem common_required (a b d h:R)(pa:0<a)(pb:0<b)(nd:0≤d)(nh:0≤h)
 (eq:a*d+b*h=0):d=0 ∧ h=0:=by
 have kd:=OrderedRing.mul_nonneg (show 0≤a by grind) nd
 have kh:=OrderedRing.mul_nonneg (show 0≤b by grind) nh
 constructor
 · apply Classical.byContradiction;intro bad
   have pos:=OrderedRing.mul_pos pa (show 0<d by grind);grind
 · apply Classical.byContradiction;intro bad
   have pos:=OrderedRing.mul_pos pb (show 0<h by grind);grind
#print axioms covariance
#print axioms nonzero_insertion
#print axioms right_fundamental
#print axioms straight_gap
#print axioms common_required
end LQG.Kinematics.ChargedImpurity
