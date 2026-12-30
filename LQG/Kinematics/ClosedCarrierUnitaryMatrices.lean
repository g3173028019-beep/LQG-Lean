import LQG.Kinematics.ClosedCarrierRationalSU2
/-! Explicit identification of rational unit quaternions with *all* two
by two determinant-one unitary matrices over Q[i]. The inverse direction
follows from the adjugate identity, so the quaternion model has not
selected a commuting or otherwise smaller subfamily of rational points. -/
namespace LQG.Kinematics.ClosedCarrier.RationalSpin
structure C where
  re : Rat
  im : Rat
  deriving DecidableEq
namespace C
def add (z w:C) : C := ⟨z.re+w.re,z.im+w.im⟩
def sub (z w:C) : C := ⟨z.re-w.re,z.im-w.im⟩
def mul (z w:C) : C := ⟨z.re*w.re-z.im*w.im,z.re*w.im+z.im*w.re⟩
def conj (z:C) : C := ⟨z.re,-z.im⟩
def neg (z:C) : C := ⟨-z.re,-z.im⟩
def ofRat (r:Rat) : C := ⟨r,0⟩
theorem ext {z w:C} (hr:z.re=w.re) (hi:z.im=w.im) : z=w := by cases z;cases w;grind
end C
structure Mat where
  a : C
  b : C
  c : C
  d : C
  deriving DecidableEq
namespace Mat
def product (p q : Mat) : Mat :=
  ⟨(p.a.mul q.a).add (p.b.mul q.c),(p.a.mul q.b).add (p.b.mul q.d),
    (p.c.mul q.a).add (p.d.mul q.c),(p.c.mul q.b).add (p.d.mul q.d)⟩
def adjoint (p : Mat) : Mat := ⟨p.a.conj,p.c.conj,p.b.conj,p.d.conj⟩
def adjugate (p : Mat) : Mat := ⟨p.d,p.b.neg,p.c.neg,p.a⟩
def eye : Mat := ⟨.ofRat 1,.ofRat 0,.ofRat 0,.ofRat 1⟩
def det (p : Mat) : C := (p.a.mul p.d).sub (p.b.mul p.c)
def tr (p : Mat) : C := p.a.add p.d
def embed (q : Q) : Mat := ⟨⟨q.a,q.b⟩,⟨q.c,q.d⟩,⟨-q.c,q.d⟩,⟨q.a,-q.b⟩⟩
def shape (p : Mat) : Q := ⟨p.a.re,p.a.im,p.b.re,p.b.im⟩
theorem ext {x y:Mat} (a:x.a=y.a) (b:x.b=y.b) (c:x.c=y.c) (d:x.d=y.d) : x=y := by cases x;cases y;grind
theorem assoc (p q r : Mat) : product (product p q) r=product p (product q r) := by
  apply ext <;> apply C.ext <;> dsimp [product,C.mul,C.add] <;> grind
theorem one_left (q : Mat) : product eye q=q := by
  apply ext <;> apply C.ext <;> dsimp [eye,product,C.ofRat,C.mul,C.add] <;> grind
theorem one_right (q : Mat) : product q eye=q := by
  apply ext <;> apply C.ext <;> dsimp [eye,product,C.ofRat,C.mul,C.add] <;> grind
theorem adjugate_identity (q : Mat) : product q q.adjugate=⟨q.det,.ofRat 0,.ofRat 0,q.det⟩ := by
  apply ext <;> apply C.ext <;> dsimp [product,adjugate,det,C.mul,C.add,C.neg,C.ofRat,C.sub] <;> grind
theorem determinant (q : Q) : (embed q).det=C.ofRat q.norm := by
  apply C.ext <;> dsimp [det,embed,C.mul,C.sub,C.ofRat,Q.norm] <;> grind
theorem mul_embed (q p : Q) : product (embed q) (embed p)=embed (Q.product q p) := by
  apply ext <;> apply C.ext <;> dsimp [product,embed,C.mul,C.add,Q.product] <;> grind
theorem adj_embed (q : Q) : (embed q).adjoint=embed q.bar := by
  apply ext <;> apply C.ext <;> dsimp [adjoint,embed,C.conj,Q.bar] <;> grind
theorem embed_eye : embed Q.eye=eye := by
  apply ext <;> apply C.ext <;> dsimp [embed,Q.eye,eye,C.ofRat] <;> grind
def SpecialUnitary (q : Mat) : Prop := q.det=.ofRat 1 ∧ product q.adjoint q=eye
theorem valid (q : U) : (embed q.val).SpecialUnitary := by
  constructor
  · rw [determinant,q.property]
  · rw [adj_embed,mul_embed,Q.bar_mul,q.property];exact embed_eye
theorem restored (p : Mat) (h : SpecialUnitary p) : embed (shape p)=p := by
  have h1:product p p.adjugate=eye := by rw [adjugate_identity,h.1];rfl
  have e:p.adjoint=p.adjugate := by
    calc p.adjoint=product p.adjoint eye := (one_right _).symm
         _=product (product p.adjoint p) p.adjugate := by rw [assoc,h1]
         _=p.adjugate := by rw [h.2,one_left]
  have c:=congrArg Mat.b e
  have d:=congrArg Mat.a e
  apply ext
  · rfl
  · rfl
  · apply C.ext
    · exact (congrArg C.re c).symm
    · have hi:=congrArg C.im c;change -p.c.im= -p.b.im at hi
      change p.b.im=p.c.im;grind
  · exact d
theorem realizes_all (p : Mat) : p.SpecialUnitary ↔ ∃q:U,embed q.val=p := by
  constructor
  · intro h
    have e:=restored p h
    have k:=congrArg C.re ((determinant (shape p)).symm.trans ((congrArg det e).trans h.1))
    exact ⟨⟨shape p,k⟩,e⟩
  · rintro ⟨q,e⟩;rw [←e];exact valid q
theorem faithful {p q : Q} (h : embed p=embed q) : p=q := congrArg shape h
theorem trace_formula (q : U) : (embed q.val).tr=C.ofRat (trace q) := by
  apply C.ext <;> dsimp [tr,embed,trace,C.add,C.ofRat] <;> grind
#print axioms realizes_all
#print axioms mul_embed
#print axioms trace_formula
end Mat
end LQG.Kinematics.ClosedCarrier.RationalSpin
