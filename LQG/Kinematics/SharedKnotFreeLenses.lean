import LQG.Kinematics.SharedKnotBasedCycles
import LQG.Kinematics.WilsonGraphFrame
/-! No hidden relations among the complete based observables of two
intersecting circle supports. All lenses away from the distinguished basepoint
are independent group variables, in addition to the two cycle holonomies.
For unit quaternions their full orbit is recoverable from short Wilson words. -/
namespace LQG.Kinematics.ClosedCarrier.Gluing.CommonCycles
open Laws
universe u v
variable {P:Type v} (K:Bool→P→Prop) (o:Hit K)
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
noncomputable def frames (W:Hit K→G) (i:Bool) (x:(S K).Phase i):G:=by
  classical
  cases i with
  | false=>exact if h:K true x.val then W ⟨x.val,x.property,h⟩ else 1
  | true=>exact 1
noncomputable def realization (M:Bool→G) (W:Hit K→G):Fields (G:=G) (S K):=
  fun i=>Field.fromFrames (frames K W i) (M i)
theorem acts_at (M:Bool→G) (W:Hit K→G) (base:W o=1):
    (∀i,cycle K o (realization K M W) i=M i) ∧
    ∀p,lens K o (realization K M W) p=W p:=by
  classical
  have f (p:Hit K):frames K W false (slot K false p)=W p:=by
    change (if j:K true p.val then W ⟨p.val,p.property.1,j⟩ else 1)=W p
    rw [dif_pos p.property.2]
  have g (p:Hit K):frames K W true (slot K true p)=1:=rfl
  have anchor (i:Bool):frames K W i (slot K i o)=1:=by
    cases i
    · rw [f,base]
    · exact g o
  constructor
  · intro i;change _⁻¹*deckPower (M i) 1*_=M i;rw [anchor i,power_one,inv_unit,unitL,unitR]
  · intro p
    unfold lens leg Field.frame realization Field.fromFrames
    simp only [power_zero,f,g,base,inv_unit,unitL,unitR]
/-- Store two monodromies and all nontrivial lenses, not the constant
base lens. This form can be composed directly with quaternionic SO(3)
reconstruction on any cardinality of measured words. -/
inductive Tag (E:Type v)
  | circle (side:Bool)
  | connector (site:E)
def basic (A:Fields (G:=G) (S K)):Tag {p:Hit K // p≠o}→G
  | .circle i=>cycle K o A i
  | .connector p=>lens K o A p.val
theorem basis_complete (A B:Fields (G:=G) (S K)):Spatial (S K) A B ↔
    ∃k:G,∀j,basic K o B j=k*basic K o A j*k⁻¹:=by
  rw [whole K o]
  constructor
  · rintro ⟨k,loops,extra⟩
    exact ⟨k,fun j=>by cases j with | circle i=>exact loops i | connector p=>exact extra p.val⟩
  · rintro ⟨k,e⟩
    refine ⟨k,fun i=>e (.circle i),fun p=>?_⟩
    by_cases h:p=o
    · subst p;rw [at_base,at_base,unitR,inverseR]
    · exact e (.connector ⟨p,h⟩)
theorem free_basis (F:Tag {p:Hit K // p≠o}→G):∃A:Fields (G:=G) (S K),basic K o A=F:=by
  classical
  let M:=fun i=>F (.circle i)
  let W:=fun p:Hit K=>if h:p=o then 1 else F (.connector ⟨p,h⟩)
  have b:W o=1:=by dsimp [W];simp
  have ⟨cycles,lenses⟩:=acts_at K o M W b
  refine ⟨realization K M W,funext fun j=>?_⟩
  cases j with
  | circle i=>exact cycles i
  | connector p=>simpa only [basic,lenses,W,dif_neg p.property] 
open PetalOrientation
theorem spin_Wilson {R:Type u} [Lean.Grind.CommRing R] [Euclidean R] (half:∀a b:R,2*a=2*b→a=b)
    (A B:Fields (G:=Spin R) (S K)):
    Spatial (S K) A B ↔ Small (fun j=>(basic K o A j).val) (fun j=>(basic K o B j).val):=
  (basis_complete K o A B).trans (Spin.residual half ..)
#print axioms free_basis
#print axioms spin_Wilson
end LQG.Kinematics.ClosedCarrier.Gluing.CommonCycles
