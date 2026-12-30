import LQG.Kinematics.MatterLoopCentralizer

/-! At two noncommuting *compact unitary* loop holonomies the four
matrix polynomials I,A,B,AB really span every complex two-spin tensor
(after untwisting the second index). This can fail for nonnormal
triangular SL(2,C) data, so the compact reality condition matters.
The proof gives inversion coefficients and the exact singular
denominator, with no diagonalization or choice of eigenstate. -/
namespace LQG.Kinematics.Matter
open TwoPetal
universe u
variable {K:Type u} [Lean.Grind.Field K]
def matrixComm (A B:M K):M K:=(A.prod B).sub (B.prod A)
structure Triple (K:Type u) where
  x:K
  y:K
  z:K
def axial (A:M K):Triple K:=⟨A.b,A.c,A.d-A.a⟩
def triple (p q r:Triple K):K:=
  p.x*(q.y*r.z-q.z*r.y)+p.y*(q.z*r.x-q.x*r.z)+p.z*(q.x*r.y-q.y*r.x)
def denom (A B:M K):K:=triple (axial A) (axial B) (axial (A.prod B))
theorem denominator_is_commutator (A B:M K):denom A B=(matrixComm A B).det:=by
  dsimp [denom,triple,axial,matrixComm,M.sub,M.det,M.prod];grind
structure Weights (K:Type u) where
  ident:K
  first:K
  second:K
  both:K
def realize (A B:M K) (w:Weights K):M K:=
  (((scalar w.ident).add (M.scale w.first A)).add (M.scale w.second B)).add (M.scale w.both (A.prod B))
def solve (A B X:M K):Weights K:=
  let d:=(denom A B)⁻¹
  let a:=triple (axial X) (axial B) (axial (A.prod B))*d
  let b:=triple (axial A) (axial X) (axial (A.prod B))*d
  let c:=triple (axial A) (axial B) (axial X)*d
  ⟨X.a-a*A.a-b*B.a-c*(A.prod B).a,a,b,c⟩
private theorem cramer (p q r v:Triple K) {d:K} (h:triple p q r*d=1):
    let a:=triple v q r*d;let b:=triple p v r*d;let c:=triple p q v*d
    a*p.x+b*q.x+c*r.x=v.x ∧ a*p.y+b*q.y+c*r.y=v.y ∧ a*p.z+b*q.z+c*r.z=v.z:=by
  dsimp [triple] at *;exact ⟨by grind,by grind,by grind⟩
theorem reconstruct (A B X:M K) (nz:denom A B≠0):realize A B (solve A B X)=X:=by
  obtain ⟨h1,h2,h3⟩:=cramer (axial A) (axial B) (axial (A.prod B)) (axial X)
    (Lean.Grind.Field.mul_inv_cancel nz)
  apply M.ext <;> dsimp [realize,solve,M.scale,scalar,M.eye,M.add,denom,axial] at * <;> grind
private theorem back (p q r:Triple K) (x y z:K):
    let v:Triple K:=⟨x*p.x+y*q.x+z*r.x,x*p.y+y*q.y+z*r.y,x*p.z+y*q.z+z*r.z⟩
    triple v q r=x*triple p q r ∧ triple p v r=y*triple p q r ∧ triple p q v=z*triple p q r:=by
  dsimp [triple];exact ⟨by grind,by grind,by grind⟩
theorem identify (A B:M K) (w:Weights K) (nz:denom A B≠0):solve A B (realize A B w)=w:=by
  have iv:=Lean.Grind.Field.mul_inv_cancel nz
  obtain ⟨u,v,t⟩:=back (axial A) (axial B) (axial (A.prod B)) w.first w.second w.both
  let Y:=realize A B w
  have q:axial Y=⟨w.first*(axial A).x+w.second*(axial B).x+w.both*(axial (A.prod B)).x,
                    w.first*(axial A).y+w.second*(axial B).y+w.both*(axial (A.prod B)).y,
                    w.first*(axial A).z+w.second*(axial B).z+w.both*(axial (A.prod B)).z⟩:=by
    dsimp [Y,axial,realize,scalar,M.scale,M.eye,M.add];congr 1 <;> grind
  change solve A B Y=w;dsimp only [solve];rw [q,u,v,t]
  cases w;congr 1 <;> dsimp [denom,Y,realize,scalar,M.scale,M.eye,M.add] at iv ⊢ <;> grind
/-- The only extra reality property needed, satisfied by complex
conjugation since both terms are ordinary squared absolute values. -/
def Positive (s:Scalars K):Prop:=∀a b:K,a*s.bar a+b*s.bar b=0→a=0 ∧ b=0
theorem det_diff_vanishes (s:Scalars K) (pos:Positive s) (A B:U s)
    (h:(A.val.sub B.val).det=0):A=B:=by
  have form (D:U s):D.val.d=s.bar D.val.a ∧ D.val.c= -s.bar D.val.b:=by
    have d:=congrArg M.a D.property.2;have c:=congrArg M.c D.property.2
    dsimp [dagger,M.adj] at d c;grind
  obtain ⟨d,c⟩:=form A;obtain ⟨e,f⟩:=form B
  have relate (x y:K):s.bar (x-y)=s.bar x-s.bar y:=by
    rw [show x-y=x+(-y) from by grind,s.add,s.neg];grind
  have z:=(pos (A.val.a-B.val.a) (A.val.b-B.val.b) (by
    rw [relate,relate];dsimp [M.sub,M.det] at h;grind))
  have aa:A.val.a=B.val.a:=by grind
  have bb:A.val.b=B.val.b:=by grind
  apply Subtype.ext;apply M.ext aa bb <;> grind
theorem denominator_iff (s:Scalars K) (pos:Positive s) (A B:U s):
    denom A.val B.val=0 ↔ A*B=B*A:=by
  rw [denominator_is_commutator]
  constructor
  · exact det_diff_vanishes s pos (A*B) (B*A)
  · intro h;have e:=congrArg Subtype.val h
    change A.val.prod B.val=B.val.prod A.val at e
    unfold matrixComm;rw [e];dsimp [M.det,M.sub];grind
theorem compact_basis (s:Scalars K) (pos:Positive s) (A B:U s) (nc:A*B≠B*A):
    (∀X:M K,realize A.val B.val (solve A.val B.val X)=X) ∧
    (∀w:Weights K,solve A.val B.val (realize A.val B.val w)=w):=by
  have nz:=fun h=>nc ((denominator_iff s pos A B).mp h)
  exact ⟨fun X=>reconstruct _ _ X nz,fun w=>identify _ _ w nz⟩
#print axioms denominator_is_commutator
#print axioms compact_basis
end LQG.Kinematics.Matter
