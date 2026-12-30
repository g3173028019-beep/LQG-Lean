import LQG.Kinematics.PhysicalClosedCarrierGluing
import LQG.Kinematics.WilsonGraphFrame
/-! Two genuine carrier circles can share TWO sites. The two once-around
holonomies alone then forget a third independent loop: follow the first arc
from u to v and go back on the second carrier. Its ordered holonomy is not
even determined when *both* separate circle monodromies are trivial.
The result classifies the complete two-vertex marked winding groupoid. -/
namespace LQG.Kinematics.ClosedCarrier.Gluing.Lens
universe u
open Laws
abbrev support:Atlas.{0,0,0} Bool Bool:=⟨fun _=>Bool,fun _ x=>x⟩
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
/-- Both fields are based at u=false; toV is an actual oriented open-arm transport. -/
structure Pair (G:Type u) where
  cycle:Bool→G
  toV:Bool→G
def slots (A:Pair G):Coordinates support G:=
  ⟨fun c x=>if x then A.toV c else 1,A.cycle⟩
def mixed (A:Pair G):G:=A.toV false*(A.toV true)⁻¹
theorem mixed_route (A:Pair G):mixed A=
    (read support (slots A) false).hol false true 0*(read support (slots A) true).hol true false 0:=by
  simp only [mixed,read,slots,Field.fromFrames,Bool.false_eq_true,ite_false,ite_true,power_zero,unitL,unitR,inv_unit]
inductive Cycle | first | second | lens deriving DecidableEq
def Pair.based (A:Pair G):Cycle→G
  | .first=>A.cycle false | .second=>A.cycle true | .lens=>mixed A

theorem criterion (A B:Pair G):
    Spatial support (read support (slots A)) (read support (slots B)) ↔
      ∃h:G,∀q,B.based q=h*A.based q*h⁻¹:=by
  rw [actual_quotient support (fun _=>false)]
  constructor
  · rintro ⟨k,g,loops,legs⟩
    have anch (c:Bool):k c=g false:=by
      have anch:=legs c false
      change (1:G)=k c*1*(g false)⁻¹ at anch
      simpa only [unitR,unitL,assoc,inverseL] using (congrArg (fun x=>x*g false) anch).symm
    have p (c:Bool):B.toV c=g false*A.toV c*(g true)⁻¹:=by
      simpa only [slots,ite_true,anch,support] using legs c true
    refine ⟨g false,?_⟩
    intro q;cases q with
    | first=>exact (loops false).trans (by rw [anch];rfl)
    | second=>exact (loops true).trans (by rw [anch];rfl)
    | lens=>
      change B.toV false*(B.toV true)⁻¹=g false*(A.toV false*(A.toV true)⁻¹)*(g false)⁻¹
      rw [p,p];simp only [inv_mul,inv_inv,assoc,inv_left]
  · rintro ⟨h,hol⟩
    let v:=(B.toV true)⁻¹*h*A.toV true
    have ref:B.toV true=h*A.toV true*v⁻¹:=by simp only [v,inv_mul,inv_inv,assoc,inv_right,inv_left]
    have comp:B.toV false=h*A.toV false*v⁻¹:=by
      have w:=hol .lens
      change B.toV false*(B.toV true)⁻¹=h*(A.toV false*(A.toV true)⁻¹)*h⁻¹ at w
      simpa only [v,inv_mul,inv_inv,assoc,inverseL,unitR] using congrArg (fun x=>x*B.toV true) w
    refine ⟨fun _=>h,fun x=>if x then v else h,?_,?_⟩
    · intro c;cases c;exact hol .first;exact hol .second
    · intro c x;cases x with
      | false=>simp only [slots,support,Bool.false_eq_true,ite_false,unitR,inverseR]
      | true=>cases c;exact comp;exact ref

/-- All three independently chosen holonomies occur already before dividing by Gauss. -/
def realize (p q r:G):Pair G:=⟨fun c=>if c then q else p,fun c=>if c then 1 else r⟩
theorem realize_three (p q r:G):(realize p q r).based .first=p ∧
    (realize p q r).based .second=q ∧ (realize p q r).based .lens=r:=by
  simp only [realize,Pair.based,mixed,Bool.false_eq_true,ite_false,ite_true,inv_unit,unitR,and_self]
theorem invisible_to_separate_circles (r:G) (hr:r≠1):¬Spatial support
    (read support (slots (realize (1:G) 1 1))) (read support (slots (realize 1 1 r))):=by
  intro e;obtain ⟨h,all⟩:=(criterion ..).mp e
  have v:=all .lens
  rw [(realize_three ..).2.2,(realize_three ..).2.2,unitR,inverseR] at v
  exact hr v

open PetalOrientation
theorem su2_Wilson {R:Type u} [Lean.Grind.CommRing R] [Euclidean R] (double_inj:∀a b:R,2*a=2*b→a=b)
    (A B:Pair (Spin R)):
    Spatial support (read support (slots A)) (read support (slots B)) ↔
      Small (fun q=>(A.based q).val) (fun q=>(B.based q).val):=
    (criterion A B).trans (Spin.residual double_inj ..)
#print axioms criterion
#print axioms invisible_to_separate_circles
#print axioms su2_Wilson
end LQG.Kinematics.ClosedCarrier.Gluing.Lens
