import LQG.Kinematics.MeridianTensorWilsonTomography
import LQG.Kinematics.UnresolvedWilsonSharpRange
/-! The two pole-based mixed traces have a genuine two-dimensional image,
even with the conjugacy classes of BOTH entire circles fixed. Identify the
third based graph cycle as the relative transport between reference arms.
It permits the relative orientation at one pole to vary independently of
the relative orientation at the other, without violating any link law. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Lean.Grind.CommRing R]
def linkLens (A:Bank R):Spin R:=A (false,true)*(A (true,true))⁻¹
def conjU (x q:Spin R):Spin R:=x*q*x⁻¹
theorem at_other_end (A:Bank R):basedMix A true=
    (loop A false*conjU (linkLens A) (loop A true)).val.tr:=by
  let a:=A (false,false);let b:=A (false,true);let c:=A (true,false);let d:=A (true,true)
  change ((a⁻¹*b⁻¹⁻¹)*(c⁻¹*d⁻¹⁻¹)).val.tr=((a*b⁻¹)*conjU (b*d⁻¹) (c*d⁻¹)).val.tr
  simp only [inv_inv]
  have rev:=reverse_trace ((a⁻¹*b)*(c⁻¹*d))
  have e:((a⁻¹*b)*(c⁻¹*d))⁻¹=(d⁻¹*c*b⁻¹)*a:=by simp only [inv_mul,inv_inv,assoc]
  have tr:((d⁻¹*c*b⁻¹)*a).val.tr=(a*(d⁻¹*c*b⁻¹)).val.tr:=Q.tr_cyclic ..
  rw [←rev,e,tr]
  unfold conjU;simp only [inv_mul,inv_inv,assoc,inv_right,inv_left]
theorem compose_conj (x y q:Spin R):conjU x (conjU y q)=conjU (x*y) q:=by
  simp only [conjU,inv_mul,assoc]
def prepare (p q x y:Spin R):Bank R:=fun i=>
  if i.1 then (if i.2 then 1 else conjU x q)
  else (if i.2 then y*x⁻¹ else p*(y*x⁻¹))
theorem prepared_loops (p q x y:Spin R):
    loop (prepare p q x y) false=p ∧ loop (prepare p q x y) true=conjU x q ∧
    linkLens (prepare p q x y)=y*x⁻¹:=by
  refine ⟨?_,?_,?_⟩
  · change p*(y*x⁻¹)*(y*x⁻¹)⁻¹=p;rw [assoc,inverseR,unitR]
  · change conjU x q*(1:Spin R)⁻¹=_;rw [inv_unit,unitR]
  · change y*x⁻¹*(1:Spin R)⁻¹=_;rw [inv_unit,unitR]
theorem readings (p q x y:Spin R):
    basedMix (prepare p q x y) false=Tetra.probe q p x ∧
    basedMix (prepare p q x y) true=Tetra.probe q p y:=by
  obtain ⟨a,b,c⟩:=prepared_loops p q x y
  constructor
  · change (loop (prepare p q x y) false*loop (prepare p q x y) true).val.tr=_
    rw [a,b];exact Q.tr_cyclic ..
  · rw [at_other_end,a,b,c,compose_conj,assoc,inverseL,unitR];exact Q.tr_cyclic ..

def Realized (p q:Spin R) (a b:R):Prop:=∃A:Bank R,∃x:Spin R,
  loop A false=p ∧ loop A true=conjU x q ∧ basedMix A false=a ∧ basedMix A true=b
theorem independent_angles (p q:Spin R) (a b:R):Realized p q a b ↔
    (∃x:Spin R,Tetra.probe q p x=a) ∧ (∃y:Spin R,Tetra.probe q p y=b):=by
  constructor
  · rintro ⟨A,x,u,v,e0,e1⟩
    refine ⟨⟨x,?_⟩,⟨linkLens A*x,?_⟩⟩
    · change (loop A false*loop A true).val.tr=a at e0
      rw [u,v] at e0
      exact (Q.tr_cyclic (conjU x q).val p.val).trans e0
    · rw [at_other_end,u,v,compose_conj] at e1
      exact (Q.tr_cyclic (conjU (linkLens A*x) q).val p.val).trans e1
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    obtain ⟨u,v,_⟩:=prepared_loops p q x y;obtain ⟨a,b⟩:=readings p q x y
    exact ⟨_,x,u,v,a.trans hx,b.trans hy⟩
theorem exact_joint_image [Euclidean R] (p q:Spin R):
    ∃l r:R,l*l=q.val.v.dot q.val.v ∧ r*r=p.val.v.dot p.val.v ∧
    ∀a b:R,Realized p q a b ↔
      (∃s:R,Tetra.Allowed s ∧ a=Tetra.midpoint q p-2*l*r*(2*s-1)) ∧
      (∃t:R,Tetra.Allowed t ∧ b=Tetra.midpoint q p-2*l*r*(2*t-1)):=by
  obtain ⟨l,r,hl,hr,image⟩:=Tetra.attain q p
  exact ⟨l,r,hl,hr,fun a b=>(independent_angles p q a b).trans (and_congr (image a) (image b))⟩
#print axioms at_other_end
#print axioms independent_angles
#print axioms exact_joint_image
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
