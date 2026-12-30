import LQG.Kinematics.ALActualGaugeOrbitsAndJumps
import LQG.Kinematics.ALBodyFrameLiftSign
import LQG.Kinematics.MatterTreeGaussReduction
/-! Kinematical Hilbert-fibre trivialization on the principal orbit
set. True paths bring all magnetic sites to one vertex; replacing
the spin lift of the same SO(3) body frame by its central antipode
does not change the readout for an even total matter representation.
This is about a multiplicative Gauss intertwiner, not area domains. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection.Fiber
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
open LQG.Kinematics.Matter.GraphReduction (SiteAction)
variable {P R I W:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
 {S:Space P}
abbrev Config (S:Space P)(R:Type)[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]:=
 {A:Edge S R→Spin R // Realizable A}
def gauge (g:P→Spin R)(A:Config S R):Config S R:=⟨movedArc g A.1,actualAction A.2 g⟩
def relative (p:P)(marks:I→P)(T:∀i,Paths S R p (marks i))(A:Config S R)(i:I):Spin R:=hol A.2 (T i)
theorem genuine_sites (p:P)(marks:I→P)(T:∀i,Paths S R p (marks i))(A:Config S R)(g:P→Spin R)(i:I):
 relative p marks T (gauge g A) i=g p*relative p marks T A i*(g (marks i))⁻¹:=
 samePhysicalOrbit A.2 g _ _ (T i)
variable (ρ:SiteAction I (Spin R) W)
def normalized (K:Spin R)(routes:I→Spin R)(w:W):W:=ρ.on (fun i=>K⁻¹*routes i) w
def restored (K:Spin R)(routes:I→Spin R)(w:W):W:=ρ.on (fun i=>(routes i)⁻¹*K) w
theorem recover (K:Spin R)(routes:I→Spin R)(w:W):
 restored ρ K routes (normalized ρ K routes w)=w ∧ normalized ρ K routes (restored ρ K routes w)=w:=by
 constructor <;> dsimp only [restored,normalized] <;> rw [ρ.comp]
 · simp only [assoc,inv_right,inverseL,ρ.unit]
 · simp only [assoc,inv_right,inverseL,ρ.unit]
theorem sign_removed (even:∀w,ρ.on (fun _=>Spin.Central.minusOne) w=w)(T:I→Spin R)(w:W):
 ρ.on (fun i=>Spin.Central.minusOne*T i) w=ρ.on T w:=by rw [←ρ.comp];exact even _
theorem central_inverse:(Spin.Central.minusOne:Spin R)⁻¹=Spin.Central.minusOne:=by
 apply Subtype.ext;change Spin.Central.minusOne.val.bar=Spin.Central.minusOne.val;apply Q.ext <;>
   dsimp [Spin.Central.minusOne,Q.bar,V.neg,V.zero] <;> grind
theorem commute_center (s:Spin R):Spin.Central.minusOne*s=s*Spin.Central.minusOne:=by
 apply Subtype.ext;change Spin.Central.minusOne.val.prod s.val=s.val.prod Spin.Central.minusOne.val;apply Q.ext <;>
   dsimp [Spin.Central.minusOne,Q.prod,V.scale,V.dot,V.plus,V.cross,V.zero] <;> grind
theorem compare_lifts (even:∀w,ρ.on (fun _=>Spin.Central.minusOne) w=w)(r s:Spin R)
 (e:r=s ∨ r=s*Spin.Central.minusOne)(T:I→Spin R)(w:W):normalized ρ r T w=normalized ρ s T w:=by
 rcases e with h|h
 · rw [h]
 · subst r;unfold normalized;simp only [inv_mul,central_inverse,assoc];exact sign_removed ρ even _ _
/-- The only supplied frame datum in this lemma is equality of the
two actual adjoint axes in the two spin gauges. The deck alternative
it needs is inferred by ALBodyFrameLiftSign from SU(2) itself. -/
theorem scalarized [Euclidean R](d:∀a b:R,2*a=2*b→a=b)
 (even:∀w,ρ.on (fun _=>Spin.Central.minusOne) w=w)
 (p:P)(marks:I→P)(T:∀i,Paths S R p (marks i))(A:Config S R)(g:P→Spin R)
 (K L i j:Spin R)(nc:i*j≠j*i)
 (axis1:DressingDeck.adj L i=DressingDeck.adj (g p*K) i)
 (axis2:DressingDeck.adj L j=DressingDeck.adj (g p*K) j)(w:W):
 normalized ρ L (relative p marks T (gauge g A)) (ρ.on (fun i=>g (marks i)) w)=
 normalized ρ K (relative p marks T A) w:=by
 rw [compare_lifts ρ even L (g p*K) (DressingDeck.lift_deck d _ _ i j nc axis1 axis2)]
 unfold normalized;rw [ρ.comp];apply congrArg (fun f:I→Spin R=>ρ.on f w);funext s
 rw [genuine_sites];simp only [inv_mul,assoc,inv_left,inverseL,unitR]
#print axioms recover
#print axioms scalarized
end LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection.Fiber
