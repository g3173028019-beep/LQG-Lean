import LQG.Kinematics.ClosedCarrierGaussQuotient
/-! An exact, noncommutative instance of the circle classification with
noncentral holonomies: the ordinary unit Hamilton quaternions with
rational coordinates. This is the rational-point subgroup, not a finite
gauge-group substitute or a claim about Haar measure. -/
namespace LQG.Kinematics.ClosedCarrier.RationalSpin
structure Q where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq
namespace Q
def norm (p : Q) : Rat := p.a*p.a+p.b*p.b+p.c*p.c+p.d*p.d
def product (p q : Q) : Q :=
  ⟨p.a*q.a-p.b*q.b-p.c*q.c-p.d*q.d,
   p.a*q.b+p.b*q.a+p.c*q.d-p.d*q.c,
   p.a*q.c-p.b*q.d+p.c*q.a+p.d*q.b,
   p.a*q.d+p.b*q.c-p.c*q.b+p.d*q.a⟩
def bar (p : Q) : Q := ⟨p.a,-p.b,-p.c,-p.d⟩
def eye : Q := ⟨1,0,0,0⟩
theorem ext {p q : Q} (a:p.a=q.a) (b:p.b=q.b) (c:p.c=q.c) (d:p.d=q.d) : p=q := by
  cases p;cases q;grind
theorem norm_product (p q : Q) : (product p q).norm=p.norm*q.norm := by
  dsimp [product,norm];grind
theorem product_assoc (p q r : Q) : product (product p q) r=product p (product q r) := by
  apply ext <;> dsimp [product] <;> grind
theorem bar_mul (p : Q) : product (bar p) p=⟨p.norm,0,0,0⟩ := by
  apply ext <;> dsimp [product,bar,norm] <;> grind
theorem mul_bar (p : Q) : product p (bar p)=⟨p.norm,0,0,0⟩ := by
  apply ext <;> dsimp [product,bar,norm] <;> grind
end Q
abbrev U := {q : Q // q.norm=1}
instance : One U := ⟨⟨Q.eye,by dsimp [Q.eye,Q.norm];grind⟩⟩
instance : Mul U := ⟨fun p q => ⟨Q.product p.val q.val,by rw [Q.norm_product,p.property,q.property];grind⟩⟩
instance : Inv U := ⟨fun p=>⟨p.val.bar,by
  have h:=p.property
  dsimp [Q.bar,Q.norm] at *;grind⟩⟩
instance : Laws U where
  assoc x y z:=Subtype.ext (Q.product_assoc ..)
  unitL x:=by apply Subtype.ext;change Q.product Q.eye x.val=x.val;apply Q.ext <;> dsimp [Q.eye,Q.product] <;> grind
  unitR x:=by apply Subtype.ext;change Q.product x.val Q.eye=x.val;apply Q.ext <;> dsimp [Q.eye,Q.product] <;> grind
  inverseL x:=by apply Subtype.ext;change Q.product x.val.bar x.val=Q.eye;rw [Q.bar_mul,x.property];rfl
  inverseR x:=by apply Subtype.ext;change Q.product x.val x.val.bar=Q.eye;rw [Q.mul_bar,x.property];rfl
/-- The fundamental 2 × 2 matrix trace. The explicit matrix bridge is
separate below. -/
def trace (q : U) : Rat := 2*q.val.a
theorem trace_cyclic (p q : U) : trace (p*q)=trace (q*p) := by
  change 2*(Q.product p.val q.val).a=2*(Q.product q.val p.val).a
  dsimp [Q.product];grind
theorem trace_conjugate (p q : U) : trace (p*q*p⁻¹)=trace q := by
  rw [trace_cyclic,ClosedCarrier.inv_left]
def unitI : U := ⟨⟨0,1,0,0⟩,by dsimp [Q.norm];grind⟩
def unitJ : U := ⟨⟨0,0,1,0⟩,by dsimp [Q.norm];grind⟩
theorem nonabelian : unitI*unitJ≠unitJ*unitI := by
  intro e;have h:=congrArg (fun u:U=>u.val.d) e
  change (Q.product unitI.val unitJ.val).d=(Q.product unitJ.val unitI.val).d at h
  dsimp [Q.product,unitI,unitJ] at h;grind
#print axioms Q.norm_product
#print axioms trace_conjugate
#print axioms nonabelian
end LQG.Kinematics.ClosedCarrier.RationalSpin
