import LQG.Kinematics.SharedKnotFreeLenses
import LQG.Kinematics.UnresolvedWilsonSharpRange
/-! At each true shared point, multiply the two unambiguously oriented
once-around monodromies based at THAT point. These gauge invariant
Wilson readings can vary independently across the entire true contact
set while the individual loop classes remain fixed. All changes are
implemented by actual winding fields; shared-path holonomies are not
wrongly declared independent. -/
namespace LQG.Kinematics.ClosedCarrier.Gluing.CommonCycles
open Laws PetalOrientation
universe u v
variable {P:Type v} (K:Bool→P→Prop) (o:Hit K)
variable {R:Type u} [Lean.Grind.CommRing R]
def mixedTrace (A:Fields (G:=Spin R) (S K)) (p:Hit K):R:=
  ((A false).monodromy (slot K false p)*(A true).monodromy (slot K true p)).val.tr
private theorem comm_trace (u v:Spin R):(u*v).val.tr=(v*u).val.tr:=Q.tr_cyclic ..
private theorem conj_trace (u v:Spin R):(u*v*u⁻¹).val.tr=v.val.tr:=by
  rw [comm_trace _ u⁻¹,inv_left]
theorem physical_base_read (A:Fields (G:=Spin R) (S K)) (p:Hit K):
    mixedTrace K A p=Tetra.probe (cycle K o A true) (cycle K o A false) (lens K o A p):=by
  let a:=leg K o A false p;let b:=leg K o A true p;let u:=cycle K o A false;let v:=cycle K o A true
  have f:(A false).monodromy (slot K false p)=a⁻¹*u*a:=(A false).move_base .. 
  have g:(A true).monodromy (slot K true p)=b⁻¹*v*b:=(A true).move_base ..
  unfold mixedTrace;rw [f,g]
  let L:=a*b⁻¹
  have E:(a⁻¹*u*a)*(b⁻¹*v*b)=a⁻¹*(u*(L*v*L⁻¹))*a:=by
    simp only [L,inv_mul,inv_inv,assoc,inv_left,inverseL,unitR]
  rw [E,←inv_inv a]
  have whole:((a⁻¹*(u*(L*v*L⁻¹)))*(a⁻¹)⁻¹).val.tr=(u*(L*v*L⁻¹)).val.tr:=conj_trace .. 
  simp only [inv_inv] at whole ⊢
  rw [whole,comm_trace];rfl
theorem genuine_joint_realization (u v:Spin R) (T:Hit K→Spin R):
    ∃A:Fields (G:=Spin R) (S K),cycle K o A false=u ∧ cycle K o A true=T o*v*(T o)⁻¹ ∧
      ∀p,mixedTrace K A p=Tetra.probe v u (T p):=by
  let M:=fun i:Bool=>if i then T o*v*(T o)⁻¹ else u
  let W:=fun p=>T p*(T o)⁻¹
  have once:W o=1:=inverseR ..
  obtain ⟨m,l⟩:=acts_at K o M W once
  refine ⟨realization K M W,m false,m true,fun p=>?_⟩
  rw [physical_base_read K o,m,m,l]
  change ((W p*(T o*v*(T o)⁻¹)*(W p)⁻¹)*u:Spin R).val.tr=((T p*v*(T p)⁻¹)*u:Spin R).val.tr
  simp only [W,inv_mul,inv_inv,assoc,inv_left,inverseL,unitR]
theorem joint_interval [Euclidean R] (u v:Spin R):
    ∃l r:R,l*l=v.val.v.dot v.val.v ∧ r*r=u.val.v.dot u.val.v ∧
      ∀f:Hit K→R,(∃A:Fields (G:=Spin R) (S K),∃g:Spin R,
        cycle K o A false=u ∧ cycle K o A true=g*v*g⁻¹ ∧ mixedTrace K A=f) ↔
        ∀p,∃t:R,Tetra.Allowed t ∧ f p=Tetra.midpoint v u-2*l*r*(2*t-1):=by
  obtain ⟨l,r,l2,r2,range⟩:=Tetra.attain v u
  refine ⟨l,r,l2,r2,fun f=>?_⟩
  constructor
  · rintro ⟨A,g,U,V,e⟩ p
    apply (range _).mp;refine ⟨lens K o A p*g,?_⟩
    rw [←e,physical_base_read K o,U,V]
    let D:=lens K o A p
    change (((D*g)*v*(D*g)⁻¹)*u:Spin R).val.tr=((D*(g*v*g⁻¹)*D⁻¹)*u:Spin R).val.tr
    simp only [inv_mul,assoc]
  · intro possible
    have y:∀p,∃x:Spin R,Tetra.probe v u x=f p:=fun p=>(range _).mpr (possible p)
    let T:=fun p=>Classical.choose (y p)
    obtain ⟨A,U,V,z⟩:=genuine_joint_realization K o u v T
    exact ⟨A,T o,U,V,funext (fun p=>(z p).trans (Classical.choose_spec (y p)))⟩
#print axioms physical_base_read
#print axioms genuine_joint_realization
#print axioms joint_interval
end LQG.Kinematics.ClosedCarrier.Gluing.CommonCycles
