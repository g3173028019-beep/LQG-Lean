import LQG.Kinematics.AnalyticMeshSpinCentralizers
/-! Point automorphisms of the actual round spatial S³, represented
by unit quaternions. Distinguishable nonzero polymer scalar marks
are transported as spatial points (not holonomies). A marked spin
fibre at p retains a full SU(2), a circle, or just its centre,
according to the actual relative positions of the neutral marks. -/
namespace LQG.Kinematics.KS.RoundReferences
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
variable {R:Type}[Lean.Grind.CommRing R]{I:Type}
def motion (l h q:Spin R):Spin R:=l*q*h⁻¹
theorem base_fix (l h p:Spin R):motion l h p=p ↔ l=p*h*p⁻¹:=by
 constructor
 · intro a
   have eq:=congrArg (fun q:Spin R=>q*h*p⁻¹) a
   simpa only [motion,assoc,inv_left,inverseR,unitR] using eq
 · rintro rfl
   simp only [motion,assoc,inv_left,inverseR,unitR]
def rel (p q:Spin R):Spin R:=p⁻¹*q
def stabilizes (l h p:Spin R)(marks:I→Spin R):Prop:=
 motion l h p=p ∧ ∀i,motion l h (marks i)=marks i
theorem transport_to_base (p h q:Spin R):
 rel p (motion (p*h*p⁻¹) h q)=h*rel p q*h⁻¹:=by
 simp only [rel,motion,assoc,inv_left]
theorem all_marks (l h p:Spin R)(marks:I→Spin R):
 stabilizes l h p marks ↔ l=p*h*p⁻¹ ∧ Spin.Central.holds (fun i=>rel p (marks i)) h:=by
 constructor
 · rintro ⟨base,tests⟩
   have e:=(base_fix l h p).1 base
   refine ⟨e,?_⟩
   subst l
   intro i
   have a:=congrArg (rel p) (tests i)
   rw [transport_to_base] at a
   have b:=congrArg (fun z:Spin R=>z*h) a
   simpa only [assoc,inverseL,unitR] using b
 · rintro ⟨rfl,right⟩
   refine ⟨(base_fix _ _ _).2 rfl,?_⟩
   intro i
   have eq:rel p (motion (p*h*p⁻¹) h (marks i))=rel p (marks i):=by
     rw [transport_to_base,right i,assoc,inverseR,unitR]
   have b:=congrArg (fun z:Spin R=>p*z) eq
   simpa only [rel,inv_right] using b
theorem all_at_poles (d:∀a b:R,2*a=2*b→a=b)(p h:Spin R)(marks:I→Spin R)
 (poles:∀i,(rel p (marks i)).val.v=V.zero):stabilizes (p*h*p⁻¹) h p marks:=
 (all_marks _ _ _ _).2 ⟨rfl,Spin.Central.center_bank d _ poles h⟩
variable [Euclidean R]
theorem one_direction (d:∀a b:R,2*a=2*b→a=b)(p:Spin R)(q:I→Spin R)
 (comm:∀i j,rel p (q i)*rel p (q j)=rel p (q j)*rel p (q i))
 (i:I)(notPole:(rel p (q i)).val.v≠V.zero):
 ∃a:V R,Spin.Central.unitAxis a ∧ ∀h:Spin R,
 stabilizes (p*h*p⁻¹) h p q ↔ Spin.Central.side a h:=by
 obtain ⟨a,unit,_,h⟩:=Spin.Central.axis_bank d (fun k=>rel p (q k)) comm i notPole
 refine ⟨a,unit,?_⟩;intro g
 rw [all_marks, and_iff_right rfl, h]
theorem two_directions (d:∀a b:R,2*a=2*b→a=b)(p h:Spin R)(q:I→Spin R)
 (i j:I)(different:rel p (q i)*rel p (q j)≠rel p (q j)*rel p (q i)):
 stabilizes (p*h*p⁻¹) h p q ↔ h.val.v=V.zero:=by
 rw [all_marks,and_iff_right rfl]
 exact Spin.Central.irreducible_bank d _ i j different h
#print axioms all_marks
#print axioms one_direction
#print axioms two_directions
end LQG.Kinematics.KS.RoundReferences
