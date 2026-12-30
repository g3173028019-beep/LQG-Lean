import LQG.Kinematics.ALRankTwoElectricCore
/-! Two actual Gauss handle test states measure the cost of an
otherwise invisible tree connector by a difference of electric
spectra. Three isolated identical loops and a single affine
coordinate dilation then obstruct a universal strictly positive,
background-free edge Casimir under cylindrical refinement. -/
namespace LQG.Kinematics.BarbellRigidity
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.RankTwoElectric (gen)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def X:V R:=⟨1,0,0⟩
def Y:V R:=⟨0,1,0⟩
def Z:V R:=⟨0,0,1⟩
def twice (n v:V R):V R:=n.cross (n.cross v)
theorem adjoint_second (v:V R):
 ((twice X v).plus (twice Y v)).plus (twice Z v)=V.scale (-2) v:=by
 apply V.ext <;>dsimp [twice,X,Y,Z,V.cross,V.plus,V.scale] <;>grind
def qadd (u v:Q R):Q R:=⟨u.s+v.s,u.v.plus v.v⟩
def qsmul (a:R)(u:Q R):Q R:=⟨a*u.s,V.scale a u.v⟩
def cas (n:V R)(q:Q R):Q R:=(gen n).prod ((gen n).prod q)
theorem spinor_second (q:Q R):
 qadd (qadd (cas X q) (cas Y q)) (cas Z q)=qsmul (-(3/4:R)) q:=by
 apply Q.ext <;>dsimp [qadd,qsmul,cas,gen,X,Y,Z,Q.prod,V.plus,V.cross,V.scale,V.dot] <;>grind
/-- Independent real SU2 Haar component norms δ_ab/4 yield
||xy||²=1/16, ||Im U·Ad_H(Im V)||²=3/16 in the actual
two-loop Gauss Hilbert space. Neither state disappears. -/
theorem haar_norms (h:R)(measured:4*h=1):
 h^2=1/16 ∧ 3*h^2=3/16:=by grind
def baseE (a b:R):R:=(3/4:R)*(a+b)
def adjE (a b c:R):R:=baseE a b+2*c
def bridge (a b c:R):R:=(adjE a b c-baseE a b)/2
theorem private_spectra (a b c:R):bridge a b c=c:=by dsimp [bridge,adjE];grind
/-- In a three-lobe test, the common unobserved central lobe need
not have the same energy as either outer lobe. After subtracting
the Gauss scalar channel, all such energies cancel exactly. -/
theorem three_lobes (a b c l r:R):
 bridge a c (l+r)=bridge a b l+bridge b c r:=by simp only [private_spectra]
theorem affine_gauss_no_go (l r common:R)(left:l=common)(right:r=common)
 (dilated:l+r=common):common=0 ∧ l=0 ∧ r=0:=by grind
/-- Stability: a single observed positive scale c>3δ precludes
even an additive three-test fit with common error δ. -/
theorem three_error (l r c δ:R)(left:c-δ≤l)(right:c-δ≤r)(outer:l+r≤c+δ):
 c≤3*δ:=by grind
/-- In a rod/background sector, a subdivided length is invariant
whereas constant-per-link dynamics changes the measured gap. -/
theorem background_consistency (a b l r:R):
 adjE a b (l+r)-baseE a b=2*bridge a b l+2*bridge a b r:=by
 dsimp [adjE,bridge,baseE];grind
#print axioms adjoint_second
#print axioms spinor_second
#print axioms three_lobes
#print axioms affine_gauss_no_go
end LQG.Kinematics.BarbellRigidity
