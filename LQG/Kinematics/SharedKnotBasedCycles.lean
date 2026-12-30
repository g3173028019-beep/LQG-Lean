import LQG.Kinematics.PhysicalSharedVertexDescent
/-! Two complete circle-support fields that meet at an arbitrary nonempty
set of sites. A common basepoint, the two physical monodromies, and one
out-and-back lens at *each other shared point* give a complete set of
based cycle variables. They are all freely realizable simultaneously;
the only remaining gauge is one simultaneous conjugation. -/
namespace LQG.Kinematics.ClosedCarrier.Gluing.CommonCycles
open Laws
universe u v
variable {P:Type v} (K:Bool→P→Prop)
def graph:Atlas Bool P:=⟨fun i=>{p:P // K i p},fun _ p=>p.val⟩
abbrev Hit:={p:P // K false p ∧ K true p}
def slot (i:Bool) (p:Hit K):(graph K).Phase i:=⟨p.val,by cases i;exact p.property.1;exact p.property.2⟩
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
variable (o:Hit K)
abbrev S:=graph K
def cycle (A:Fields (G:=G) (S K)) (i:Bool):G:=(A i).monodromy (slot K i o)
def leg (A:Fields (G:=G) (S K)) (i:Bool) (p:Hit K):G:=(A i).frame (slot K i o) (slot K i p)
def lens (A:Fields (G:=G) (S K)) (p:Hit K):G:=leg K o A false p*(leg K o A true p)⁻¹
theorem actual_loop (A:Fields (G:=G) (S K)) (p:Hit K):lens K o A p=
    (A false).hol (slot K false o) (slot K false p) 0*(A true).hol (slot K true p) (slot K true o) 0:=by
  change _*( (A true).hol _ _ 0)⁻¹=_
  rw [(A true).reverse];rfl
theorem at_base (A:Fields (G:=G) (S K)):lens K o A o=1:=by
  unfold lens leg Field.frame;rw [(A false).unit,(A true).unit,inv_unit,unitL]
private theorem mix_iff (a b c d k:G):
    c⁻¹*k*a=d⁻¹*k*b ↔ c*d⁻¹=k*(a*b⁻¹)*k⁻¹:=by
  constructor
  · intro e;have v:=congrArg (fun x=>c*x*(b⁻¹*k⁻¹)) e
    simpa only [assoc,inv_right,inverseR,unitL,unitR] using v.symm
  · intro e;have v:=congrArg (fun x=>c⁻¹*x*(k*b)) e
    simpa only [assoc,inv_right,inv_left,inverseL,unitL,unitR] using v.symm
theorem whole (A B:Fields (G:=G) (S K)):
    Spatial (S K) A B ↔ ∃k:G,(∀i,cycle K o B i=k*cycle K o A i*k⁻¹) ∧
      ∀p:Hit K,lens K o B p=k*lens K o A p*k⁻¹:=by
  let X:=recover (S K) (fun i=>slot K i o) A
  let Y:=recover (S K) (fun i=>slot K i o) B
  have anchor (k:Bool→G) (i:Bool):atGauge (S K) X Y k i (slot K i o)=k i:=by
    change ((B i).hol _ _ 0)⁻¹*k i*(A i).hol _ _ 0=_
    rw [(B i).unit,(A i).unit,inv_unit,unitL,unitR]
  rw [fields_iff_matching (S K) (fun i=>slot K i o)]
  constructor
  · rintro ⟨k,loops,checks⟩
    have b:k false=k true:=(anchor k false).symm.trans ((checks false (slot K false o) true (slot K true o) rfl).trans (anchor k true))
    refine ⟨k false,?_,?_⟩
    · intro i;cases i
      · exact loops false
      · rw [b];exact loops true
    · intro p
      apply (mix_iff (leg K o A false p) (leg K o A true p) (leg K o B false p) (leg K o B true p) _).mp
      have E:=checks false (slot K false p) true (slot K true p) rfl
      change _⁻¹*k false*_= _⁻¹*k true*_ at E;rw [←b] at E;exact E
  · rintro ⟨k,loops,hits⟩
    refine ⟨fun _=>k,loops,?_⟩
    have cross (x:(S K).Phase false) (y:(S K).Phase true) (e:x.val=y.val):
        atGauge (S K) X Y (fun _=>k) false x=atGauge (S K) X Y (fun _=>k) true y:=by
      obtain ⟨p,hp⟩:=x;obtain ⟨q,hq⟩:=y
      change p=q at e;subst q
      let joint:Hit K:=⟨p,hp,hq⟩
      exact (mix_iff _ _ _ _ k).mpr (hits joint)
    intro i x j y e;cases i <;> cases j
    · exact congrArg _ (Subtype.ext e)
    · exact cross x y e
    · exact (cross y x e.symm).symm
    · exact congrArg _ (Subtype.ext e)
#print axioms actual_loop
#print axioms whole
end LQG.Kinematics.ClosedCarrier.Gluing.CommonCycles
