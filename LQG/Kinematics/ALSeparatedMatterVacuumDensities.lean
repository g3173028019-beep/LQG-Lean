import LQG.Kinematics.MatterOpenWilsonSinglet
/-! A gauge-invariant density is not a Gauss-invariant vector.
On a gravitational AL vacuum with two distinct marked fundamental
sites the local gauge factors are independent. The only commuting
two-spin density is scalar, even though there is no fixed vector.
The matrices used here are genuine unitary spin phase/flip gates. -/
namespace LQG.Kinematics.Matter.SeparatedVacuum
open Lean.Grind
open LQG.Kinematics.TwoPetal (M)
variable {K:Type}[CommRing K](s:Scalars K)
abbrev Site:=Bool×Bool
def eig (i:Bool):K:=if i then -s.i else s.i
def flipCoefficient (i:Bool):K:=if i then 1 else -1
def ket (i:Bool):K×K:=if i then (0,1) else (1,0)
def times (r:K)(q:K×K):K×K:=(r*q.1,r*q.2)
theorem genuine_gates (i:Bool):
 leftSpin s (phaseFrame s) (ket i)=times (eig s i) (ket i) ∧
 leftSpin s (flipFrame s) (ket i)=times (flipCoefficient i) (ket (!i)):=by
 cases i <;> simp [leftSpin,phaseFrame,flipFrame,eps,ket,eig,times,flipCoefficient]
 all_goals grind
def scalarKernel (z:K)(i j:Site):K:=if i=j then z else 0
/-- Matrix elements of a sesquilinear form after the independent
actual spin actions at the two marked endpoints. -/
structure Tests (H:Site→Site→K):Prop where
 p1:∀i j,H i j=s.bar (eig s i.1)*eig s j.1*H i j
 p2:∀i j,H i j=s.bar (eig s i.2)*eig s j.2*H i j
 f1:∀i j,H i j=s.bar (flipCoefficient i.1)*flipCoefficient j.1*H (!i.1,i.2) (!j.1,j.2)
 f2:∀i j,H i j=s.bar (flipCoefficient i.2)*flipCoefficient j.2*H (i.1,!i.2) (j.1,!j.2)
private theorem mismatch {i j:Bool}{v:K}(d:i≠j)(eq:v=s.bar (eig s i)*eig s j*v):v=0:=by
 have u:=s.isq
 apply s.twice
 cases i <;> cases j <;> simp [eig,s.bar_i,s.neg] at * <;> grind
theorem unique_kernel (H:Site→Site→K)(t:Tests s H):H=scalarKernel (H (false,false) (false,false)):=by
 have off {i j:Site}(ne:i≠j):H i j=0:=by
   by_cases k:i.1=j.1
   · have d:i.2≠j.2:=fun y=>ne (Prod.ext k y)
     exact mismatch s d (t.p2 i j)
   · exact mismatch s k (t.p1 i j)
 have flip1 (i:Site):H i i=H (!i.1,i.2) (!i.1,i.2):=by
   have a:=t.f1 i i;rcases i with ⟨u,v⟩;cases u <;>simp [flipCoefficient,s.one,s.neg] at * <;>grind
 have flip2 (i:Site):H i i=H (i.1,!i.2) (i.1,!i.2):=by
   have a:=t.f2 i i;rcases i with ⟨u,v⟩;cases v <;>simp [flipCoefficient,s.one,s.neg] at * <;>grind
 funext i j
 by_cases e:i=j
 · subst j;rw [scalarKernel,ite_eq_left rfl]
   rcases i with ⟨u,v⟩
   cases u <;>cases v
   · rfl
   · exact flip2 (false,true)
   · exact flip1 (true,false)
   · exact (flip1 (true,true)).trans (flip2 (false,true))
 · rw [scalarKernel,ite_eq_right e,off e]
theorem trace_cost (z:K):scalarKernel z (false,false) (false,false)+scalarKernel z (false,true) (false,true)+
 scalarKernel z (true,false) (true,false)+scalarKernel z (true,true) (true,true)=4*z:=by
 simp [scalarKernel];grind
theorem no_pure_doublet (X:M K)(localCenter:act s (negative s) 1 X=X):X=⟨0,0,0,0⟩:=by
 change ((M.scale (-1) M.eye).prod X).prod (trans M.eye)=X at localCenter
 have a:=congrArg M.a localCenter;have b:=congrArg M.b localCenter
 have c:=congrArg M.c localCenter;have d:=congrArg M.d localCenter
 dsimp [M.eye,M.prod,M.scale,trans] at a b c d
 exact M.ext (s.twice X.a (by grind)) (s.twice X.b (by grind)) (s.twice X.c (by grind)) (s.twice X.d (by grind))
#print axioms genuine_gates
#print axioms unique_kernel
#print axioms no_pure_doublet
end LQG.Kinematics.Matter.SeparatedVacuum
