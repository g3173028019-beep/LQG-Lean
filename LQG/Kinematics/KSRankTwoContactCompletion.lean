import LQG.Kinematics.KSRankTwoPhysicalCharts
/-! Coordinate checks for the canonical positive-volume extension of
a rank-two densitized triad whose physical spatial plane is contact.
The reference volume and the two possible colour normal signs drop
out. The true Reeb field has alpha(R)=1 and contraction into d alpha
zero; consequently the completed spatial triad is nondegenerate. -/
namespace LQG.Kinematics.KS.TwoRank.Contact
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V)
open Cartan
variable {R:Type}[CommRing R]
def alpha (μ:R)(X Y:V R):V R:=V.scale μ (X.cross Y)
theorem reference (μ k u:R)(ku:k*u=1)(X Y:V R):
 alpha (k*μ) (V.scale u X) (V.scale u Y)=V.scale u (alpha μ X Y):=by
 apply V.ext <;> dsimp [alpha,V.scale,V.cross] <;> grind
def density (a da:V R):R:=a.dot da
/-- da is the 2-form component vector curl(alpha). Multiplying
alpha by the varying k produces grad(k)×alpha as well. -/
theorem frobenius (a da dk:V R)(k:R):
 density (V.scale k a) ((dk.cross a).plus (V.scale k da))=k*k*density a da:=by
 dsimp [density,V.dot,V.scale,V.cross,V.plus];grind
theorem cubic_measure (μ k u:R)(ku:k*u=1)(a da dk:V R):
 (k*μ)*(k*μ)*density (V.scale u a) ((dk.cross a).plus (V.scale u da))=
 μ*μ*density a da:=by rw [frobenius];grind
def reeb (da:V R)(inv:R):V R:=V.scale inv da
theorem reeb_pair (a da:V R)(inv:R)(contact:inv*density a da=1):
 a.dot (reeb da inv)=1:=by dsimp [density,reeb,V.dot,V.scale] at *;grind
theorem null_curvature (da:V R)(inv:R):(reeb da inv).cross da=V.zero:=by
 apply V.ext <;> dsimp [reeb,V.scale,V.cross,V.zero] <;> grind
theorem completion (μ inv:R)(X Y da:V R)(h:inv*density (alpha μ X Y) da=1):
 μ*V.vol X Y (reeb da inv)=1:=by
 have h1:=reeb_pair (alpha μ X Y) da inv h
 dsimp [alpha,V.vol,V.dot,V.scale,V.cross] at h1 ⊢;grind
theorem unoriented (r:V R)(n v:V R):V.scale ((n.neg).dot v) r.neg=V.scale (n.dot v) r:=by
 apply V.ext <;> dsimp [V.dot,V.scale,V.neg] <;> grind
#print axioms cubic_measure
#print axioms completion
end LQG.Kinematics.KS.TwoRank.Contact
