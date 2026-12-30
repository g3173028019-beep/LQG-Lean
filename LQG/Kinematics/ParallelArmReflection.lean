import LQG.Kinematics.WilsonGraphFrame
/-! Endpoint exchange is NOT, in general, a spatial Gauss rotation of a
multi-arm SU(2) Wilson graph. Every oriented arm runs from u to v; the
reflection sending u↔v and preserving each arm sends each holonomy to its
inverse. With any reference arm b, form genuine closed relative loops
D_i=A_i A_b⁻¹. A reflection is gauge-exact precisely when *all* signed
triple volumes of Im(D_i) vanish. All pairwise fundamental loop readings
are blind to this distinction. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection
universe u v
open ClosedCarrier ClosedCarrier.Laws
variable {I:Type v}
section Group
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
def Relative (b:I) (A:I→G) (i:I):G:=A i*(A b)⁻¹
def VertexEq (A B:I→G):Prop:=∃g h:G,∀i,B i=g*A i*h⁻¹
def SameBased (A B:I→G):Prop:=∃g:G,∀i,B i=g*A i*g⁻¹
theorem gauge_iff (b:I) (A B:I→G):VertexEq A B ↔ SameBased (Relative b A) (Relative b B):=by
  constructor
  · rintro ⟨g,h,t⟩;refine ⟨g,?_⟩;intro i
    unfold Relative;rw [t,t];simp only [inv_mul,inv_inv,assoc,inv_left]
  · rintro ⟨g,t⟩
    let h:=(B b)⁻¹*g*A b
    refine ⟨g,h,?_⟩;intro i
    have e:=congrArg (fun x=>x*B b) (t i)
    simpa only [Relative,h,inv_mul,inv_inv,assoc,inverseL,unitR] using e
def reverse (A:I→G) (i:I):G:=(A i)⁻¹
theorem rel_reversal (b:I) (A:I→G) (i:I):
    Relative b (reverse A) i=(A b)⁻¹*((Relative b A i)⁻¹)*A b:=by
  simp only [Relative,reverse,inv_mul,inv_inv,assoc,inv_left]
theorem gauge_reverse_iff (b:I) (A:I→G):
    VertexEq A (reverse A) ↔ SameBased (Relative b A) (reverse (Relative b A)):=by
  rw [gauge_iff b]
  constructor
  · rintro ⟨g,t⟩;refine ⟨A b*g,?_⟩;intro i
    have e:=congrArg (fun x=>A b*x*(A b)⁻¹) (t i)
    simpa only [rel_reversal,reverse,inv_mul,assoc,inv_right,inverseR,unitR] using e
  · rintro ⟨g,t⟩;refine ⟨(A b)⁻¹*g,?_⟩;intro i
    rw [rel_reversal,show (Relative b A i)⁻¹=g*Relative b A i*g⁻¹ from t i]
    simp only [inv_mul,inv_inv,assoc]
end Group
variable {R:Type u} [Lean.Grind.CommRing R]
def χ (A:I→Spin R) (i j k:I):R:=V.vol (A i).val.v (A j).val.v (A k).val.v
theorem odd (A:I→Spin R) (i j k:I):χ (reverse A) i j k= -χ A i j k:=by
  change V.vol (A i).val.v.neg (A j).val.v.neg (A k).val.v.neg=_
  dsimp [χ,V.vol,V.dot,V.cross,V.neg];grind
theorem preserved {A B:I→Spin R} (h:SameBased A B) (i j k:I):χ B i j k=χ A i j k:=by
  obtain ⟨g,t⟩:=h
  have move (i:I):(B i).val.v=g.val.act (A i).val.v:=by
    rw [t];exact Q.move_vector ..
  unfold χ;rw [move,move,move,Q.act_vol _ g.property]
theorem pairwise_blind (A:I→Spin R) (i j:I):
    (Relative j (reverse A) i).val.tr=(Relative j A i).val.tr:=by
  rw [rel_reversal]
  have conj (g q:Spin R):(g*q*g⁻¹).val.tr=q.val.tr:=Q.tr_conjugate _ _ g.property
  have eq:=conj ((A j)⁻¹) ((Relative j A i)⁻¹)
  rw [inv_inv] at eq
  exact eq

theorem reverse_iff_zero [Euclidean R] (cinj:∀a b:R,2*a=2*b→a=b) (b:I) (A:I→Spin R):
    VertexEq A (reverse A) ↔ ∀i j k,χ (Relative b A) i j k=0:=by
  rw [gauge_reverse_iff b]
  let D:=Relative b A
  constructor
  · intro h i j k
    have e:=preserved h i j k;rw [odd] at e
    exact cinj _ _ (by grind)
  · intro zero
    have dots (i j:I): (D i).val.v.dot (D j).val.v=
        (reverse D i).val.v.dot (reverse D j).val.v:=by
      change (D i).val.v.dot (D j).val.v=(D i).val.v.neg.dot (D j).val.v.neg
      dsimp only [V.dot,V.neg];grind
    have vols (i j k:I):χ D i j k=χ (reverse D) i j k:=by
      rw [odd,show χ D i j k=0 from zero i j k];grind
    obtain ⟨g,u,vec⟩:=align_bank (fun i=>(D i).val.v) (fun i=>(reverse D i).val.v) dots vols
    refine ⟨⟨g,u⟩,?_⟩;intro i
    apply Subtype.ext
    change (D i).val.bar=g.move (D i).val
    have v:=((Q.move_vector g (D i).val).trans (vec i)).symm
    exact Q.ext (Q.move_scalar g (D i).val u).symm (congrArg V.x v) (congrArg V.y v) (congrArg V.z v)
#print axioms gauge_reverse_iff
#print axioms pairwise_blind
#print axioms reverse_iff_zero
end LQG.Kinematics.PetalOrientation.ArmReflection
