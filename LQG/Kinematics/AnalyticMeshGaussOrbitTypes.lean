import LQG.Kinematics.AnalyticMeshGaussCentralCircle
/-! The graph's full local gauge stabilizer, entirely in terms of Wilson
measurements along actual connected routes. Singular components do not
force all other components to be singular. Triple traces may distinguish
inequivalent configurations even when all these isotropy tests agree. -/
noncomputable section
namespace LQG.Kinematics.PetalOrientation.Graph
universe u v w
open Spin.Central
variable {V:Type v}{E:Type w}{R:Type u}[Lean.Grind.Field R] [Euclidean R]
def bank (Γ:Graph V E)(A:E→Spin R)(c:Γ.Component):{e:E // Γ.label (Γ.s e)=c}→Spin R:=
 Γ.normalized.petals A c
theorem accepts (Γ:Graph V E)(A:E→Spin R)(g:V→Spin R):Γ.fixes A g ↔
 (∀c:Γ.Component,holds (Γ.bank A c) (Γ.atBases g c)) ∧ Γ.propagate A (Γ.atBases g)=g:=by
 constructor
 · intro fix;have k:=Γ.restrict_fixes A g fix
   exact ⟨fun c e=>by simpa only [bank,Routes.petals,e.property] using k e.val,Γ.lift_restrict A g fix⟩
 · intro h
   have k:Γ.commutesWithBank A (Γ.atBases g):=fun e=>h.1 (Γ.label (Γ.s e)) ⟨e,rfl⟩
   exact h.2 ▸ Γ.lifted_fixes A (Γ.atBases g) k
/-- Distinguish SU(2), explicit (multiplicative) complex unit circle and
the two scalar signs using only spin-1/2 single and pair traces. -/
theorem classify (d:∀a b:R,2*a=2*b→a=b)(Γ:Graph V E)(A:E→Spin R)(c:Γ.Component):
 let B:=Γ.bank A c
 ((∀i,axialDiscriminant (B i).val.tr=0) ∧ (∀g,holds B g)) ∨
 ((∃i,axialDiscriminant (B i).val.tr≠0) ∧ (∀i j,pairDiscriminant (B i).val.tr (B j).val.tr ((B i).val.prod (B j).val).tr=0) ∧
  ∃(a:_)(unit:unitAxis a),∀g,holds B g ↔ ∃u:Circle R,Circle.spin a unit u=g) ∨
 ((∃i j,pairDiscriminant (B i).val.tr (B j).val.tr ((B i).val.prod (B j).val).tr≠0) ∧
  ∀g,holds B g ↔ g=1 ∨ g=minusOne):=by
 let B:=Γ.bank A c
 rcases read_strata d B with h|h|h
 · exact .inl h
 · obtain ⟨nz,zero,a,unit,_,id⟩:=h
   refine .inr (.inl ⟨nz,zero,a,unit,fun g=>?_⟩)
   rw [id g];exact ⟨Circle.onto_axis a unit g,fun ⟨u,eq⟩=>eq ▸ Circle.lies a unit u⟩
 · exact .inr (.inr ⟨h.1,fun g=>(h.2 g).trans (signed_center g)⟩)
#print axioms classify
#print axioms accepts
end LQG.Kinematics.PetalOrientation.Graph
