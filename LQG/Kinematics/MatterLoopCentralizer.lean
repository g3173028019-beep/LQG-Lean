import LQG.Kinematics.MatterDoubletFrames

/-! Elementary two-by-two matrix centralizer needed at each loop-holonomy
stratum. Scalar coefficients are arbitrary complex numbers, not assumed
real. A matrix commuting with a noncentral A is uniquely aI+bA.
The conclusion includes repeated, nondiagonalizable eigenvalues; it
needs no eigenbasis choice and no compact-group representation theorem. -/
namespace LQG.Kinematics.Matter
open TwoPetal
universe u
variable {K:Type u} [Lean.Grind.Field K]
def scalar (a:K):M K:=M.scale a M.eye
def pencil (A:M K) (x y:K):M K:=(scalar x).add (M.scale y A)
def Central (A:M K):Prop:=A=scalar A.a
theorem scalar_comm (x:K) (A:M K):(scalar x).prod A=A.prod (scalar x):=by
  apply M.ext <;> dsimp [scalar,M.scale,M.eye,M.prod] <;> grind
theorem pencil_comm (A B:M K) (x y:K) (h:A.prod B=B.prod A):
    (pencil A x y).prod B=B.prod (pencil A x y):=by
  have a:=congrArg M.a h;have b:=congrArg M.b h;have c:=congrArg M.c h;have d:=congrArg M.d h
  dsimp [M.prod] at a b c d
  apply M.ext <;> dsimp [pencil,scalar,M.scale,M.eye,M.add,M.prod] <;> grind
theorem central_parts (A:M K):Central A ↔ A.b=0 ∧ A.c=0 ∧ A.d=A.a:=by
  constructor
  · intro h
    have b:=congrArg M.b h;have c:=congrArg M.c h;have d:=congrArg M.d h
    dsimp [scalar,M.scale,M.eye] at b c d;grind
  · rintro ⟨b,c,d⟩;apply M.ext <;> dsimp [scalar,M.scale,M.eye] <;> grind
theorem centralizer {A X:M K} (nc:¬Central A) (comm:A.prod X=X.prod A):
    ∃a b:K,X=pencil A a b:=by
  have ab:=congrArg M.b comm;have ac:=congrArg M.c comm;have aa:=congrArg M.a comm
  dsimp [M.prod] at *
  by_cases h:A.b=0
  · by_cases k:A.c=0
    · have e:A.a-A.d≠0:=by intro e;exact nc ((central_parts A).mpr ⟨h,k,by grind⟩)
      have inv:=Lean.Grind.Field.mul_inv_cancel e
      let b:K:=(X.a-X.d)*(A.a-A.d)⁻¹
      refine ⟨X.a-b*A.a,b,?_⟩
      have z1:X.b=0:=by grind
      have z2:X.c=0:=by grind
      apply M.ext <;> dsimp [pencil,scalar,M.scale,M.eye,M.add,b] <;> grind
    · let b:=X.c*(A.c)⁻¹
      have inv:=Lean.Grind.Field.mul_inv_cancel k
      refine ⟨X.a-b*A.a,b,?_⟩
      apply M.ext <;> dsimp [pencil,scalar,M.scale,M.eye,M.add,b] <;> grind
  · let b:=X.b*(A.b)⁻¹
    have inv:=Lean.Grind.Field.mul_inv_cancel h
    refine ⟨X.a-b*A.a,b,?_⟩
    apply M.ext <;> dsimp [pencil,scalar,M.scale,M.eye,M.add,b] <;> grind
theorem unique_pencil {A:M K} (nc:¬Central A) (a b c d:K) (eq:pencil A a b=pencil A c d):a=c ∧ b=d:=by
  have aa:=congrArg M.a eq;have ab:=congrArg M.b eq;have ac:=congrArg M.c eq;have ad:=congrArg M.d eq
  dsimp [pencil,scalar,M.scale,M.eye,M.add] at aa ab ac ad
  by_cases t:b=d
  · exact ⟨by grind,t⟩
  · exfalso;apply nc;apply (central_parts A).mpr
    have nz:b-d≠0:=by grind
    have inv:=Lean.Grind.Field.mul_inv_cancel nz;constructor
    · grind
    · exact ⟨by grind,by grind⟩
theorem joint_centralizer {A B X:M K} (nc:A.prod B≠B.prod A)
    (xa:A.prod X=X.prod A) (xb:B.prod X=X.prod B):Central X:=by
  have na:¬Central A:=by intro e;rw [e] at nc;exact nc (scalar_comm ..)
  obtain ⟨a,b,eq⟩:=centralizer na xa
  by_cases z:b=0
  · rw [eq];apply (central_parts _).mpr;dsimp [pencil,scalar,M.scale,M.eye,M.add];grind
  · exfalso;apply nc
    rw [eq] at xb;have inv:=Lean.Grind.Field.mul_inv_cancel z
    have e1:=congrArg M.a xb;have e2:=congrArg M.b xb;have e3:=congrArg M.c xb;have e4:=congrArg M.d xb
    dsimp [pencil,scalar,M.scale,M.eye,M.add,M.prod] at e1 e2 e3 e4
    apply M.ext <;> dsimp [M.prod] <;> grind
#print axioms centralizer
#print axioms unique_pencil
#print axioms joint_centralizer
end LQG.Kinematics.Matter
