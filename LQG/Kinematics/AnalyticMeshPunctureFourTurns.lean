import LQG.Kinematics.AnalyticMeshManifoldTotalWeyl
import LQG.Kinematics.WilsonFrameHalfTurns
/-! Finite nonabelian controllability at a real puncture. The same pulse
acts on the incoming factor on the right and the outgoing factor on the
left, in opposite chronological orders. Four physical SU(2) amplitudes
can therefore control the two halves independently. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind PetalOrientation ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
private theorem positive_norm (n:V R)(ne:n≠V.zero):0<n.dot n:=by
 have sq (s:R):0≤s*s:=by have j:=OrderedRing.sq_nonneg (a:=s);grind
 have x:=sq n.x;have y:=sq n.y;have z:=sq n.z
 have nz (c:R)(h:c*c=0):c=0:=by
   by_cases e:c=0;exact e
   have k:=Field.mul_inv_cancel e;have h':=congrArg (fun v:R=>v*c⁻¹) h;grind
 by_cases p:0<n.dot n;exact p
 dsimp [V.dot] at p
 exact False.elim (ne (V.ext (nz _ (by grind)) (nz _ (by grind)) (nz _ (by grind))))
theorem all_commutators (complete:orderComplete R)(q:Spin R):
 ∃a b:Spin R,a⁻¹*b⁻¹*a*b=q:=by
 obtain ⟨k,square,_⟩:=spin_half complete q
 obtain ⟨n,ne,side,_⟩:=V.perp_two (show (1:R)≠0 by grind) k.val.v V.zero
 obtain ⟨u,up,uu⟩:=field_pos_root complete _ (positive_norm n ne)
 have inv:u*u⁻¹=1:=Field.mul_inv_cancel (by grind)
 have normalized:u⁻¹*u⁻¹*(n.dot n)=1:=by rw [←uu];grind
 let m:Spin R:=⟨Q.half n u⁻¹,Q.unit_half n u⁻¹ normalized⟩
 have anti:k⁻¹*m=m*k:=by
   apply Subtype.ext;change k.val.bar.prod (Q.half n u⁻¹)=(Q.half n u⁻¹).prod k.val
   apply Q.ext <;> dsimp [Q.bar,Q.prod,Q.half,V.neg,V.scale,V.plus,V.dot,V.cross] at * <;> grind
 refine ⟨m,k,?_⟩
 calc
  m⁻¹*k⁻¹*m*k=(m⁻¹*(k⁻¹*m))*k:=by rw [assoc m⁻¹ k⁻¹ m]
  _=q:=by rw [anti,inv_left,square]
def incoming:List (Spin R)→Spin R | []=>1 | x::xs=>x*incoming xs
def outgoing:List (Spin R)→Spin R | []=>1 | x::xs=>outgoing xs*x
theorem four_turns (complete:orderComplete R)(l r:Spin R):
 ∃p:List (Spin R),p.length=4 ∧ incoming p=l ∧ outgoing p=r:=by
 obtain ⟨a,b,comm⟩:=all_commutators complete (r*l⁻¹)
 refine ⟨[l,b,a,(b*a)⁻¹],rfl,?_,?_⟩
 · simp only [incoming,unitR];rw [←assoc b a _,inverseR,unitR]
 · simp only [outgoing,unitL,inv_mul]
   change a⁻¹*b⁻¹*a*b*l=_
   rw [comm,assoc,inverseL,unitR]
#print axioms all_commutators
#print axioms four_turns
end LQG.Kinematics.AnalyticMesh.AtlasGeom

