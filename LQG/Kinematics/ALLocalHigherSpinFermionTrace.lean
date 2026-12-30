import Std.Tactic
/-! For *any* SU₂ half-integer spin j, its invariant two-fermion
singlet has an antidiagonal magnetic tensor with phase (−1)^a,
a=0..2j. Compressing one transported particle back to the same
singlet reads 2χ_j/(2j+1) for a normalized initial pair.
Check the CAR one-body contraction without a sign or dimension
assumption beyond the true antisymmetric spin metric. -/
namespace LQG.Kinematics.SingletLoopTrace
open Lean.Grind
variable {R I:Type}[CommRing R][DecidableEq I]
def total (f:I→R):List I→R | []=>0 | i::xs=>f i+total f xs
def tensor (rev:I→I)(sg:I→R)(a b:I):R:=if b=rev a then sg a else 0
theorem singlet_antisymmetric (rev:I→I)(sg:I→R)(inv:∀a,rev (rev a)=a)(flip:∀a,sg (rev a)= -sg a)(a b:I):
 tensor rev sg b a= -tensor rev sg a b:=by
 by_cases e:b=rev a
 · subst b;simp [tensor,inv,flip]
 · have k:a≠rev b:=by intro h;apply e;rw [h,inv]
   simp [tensor,e,k];grind
theorem delta (i:I)(v:R)(xs:List I)(nd:xs.Nodup):
 total (fun t=>if t=i then v else 0) xs=if i∈xs then v else 0:=by
 induction xs with
 | nil=>simp [total]
 | cons x xs ih=>
  obtain ⟨n,d⟩:=List.nodup_cons.mp nd
  by_cases p:x=i
  · subst x;simp [total,ih d,n];grind
  · simp [total,ih d,p,Ne.symm p];grind
def evolved (U:I→I→R)(rev:I→I)(sg:I→R)(xs:List I)(a b:I):R:=
 total (fun t=>U a t*tensor rev sg t b) xs+
 total (fun t=>U b t*tensor rev sg a t) xs
theorem return_row (U:I→I→R)(rev:I→I)(sg:I→R)(inv:∀a,rev (rev a)=a)
 (unit:∀a,sg a*sg a=1)(xs:List I)(nd:xs.Nodup)(a:I)(ha:a∈xs)(hr:rev a∈xs):
 tensor rev sg a (rev a)*evolved U rev sg xs a (rev a)=U a a+U (rev a) (rev a):=by
 have f:(fun t=>U a t*tensor rev sg t (rev a))=(fun t=>if t=a then U a a*sg a else 0):=by
  funext t;by_cases z:t=a
  · subst t;simp [tensor]
  · have nz:rev a≠rev t:=by intro h;have q:=congrArg rev h;rw [inv,inv] at q;exact z q.symm
    simp [tensor,z,nz];grind
 have g:(fun t=>U (rev a) t*tensor rev sg a t)=(fun t=>if t=rev a then U (rev a) (rev a)*sg a else 0):=by
  funext t;by_cases z:t=rev a
  · subst t;simp [tensor]
  · simp [tensor,z];grind
 rw [evolved,f,g,delta _ _ _ nd,delta _ _ _ nd]
 simp only [tensor,if_pos ha,if_pos hr,if_pos rfl]
 have k:=unit a;grind
def phase (R:Type)[CommRing R]:Nat→R | 0=>1 | n+1=> -phase R n
theorem phase_sq (n:Nat):phase R n*phase R n=1:=by
 induction n with | zero=>dsimp [phase];grind | succ k ih=>dsimp [phase];grind
theorem phase_add (n m:Nat):phase R (n+m)=phase R n*phase R m:=by
 induction m with | zero=>dsimp [phase];grind | succ m ih=>dsimp [phase];rw [ih];grind
theorem half_charge_spin_metric (a b k:Nat)(complement:a+b=2*k+1):
 phase R b= -phase R a:=by
 have u:=phase_add (R:=R) a b;rw [complement] at u
 have eq:2*k+1=(k+k)+1:=by omega
 rw [eq] at u
 simp only [phase,phase_add,phase_sq] at u
 have q:=phase_sq (R:=R) a;grind
#print axioms singlet_antisymmetric
#print axioms return_row
#print axioms half_charge_spin_metric
end LQG.Kinematics.SingletLoopTrace
