import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
/-! Exact trace of a positive integer power as a periodic channel
contraction, including the terminal-to-initial link and the length-one
case. This identifies the finite signed foam transfer network with a
single time-independent power series in its physical transfer matrix. -/
noncomputable section
open Matrix Finset
namespace LQG.Continuum.HanReflect
variable {J:Type*}[Fintype J][DecidableEq J]
def edges (H:Matrix J J ℂ)(n:ℕ)(x:Fin (n+1)→J):ℂ:=∏i:Fin n,H (x i.succ) (x i.castSucc)
def openPath (H:Matrix J J ℂ)(n:ℕ)(a b:J)(x:Fin n→J):ℂ:=edges H (n+1) (Fin.cons a (Fin.snoc x b))
theorem edges_prepend (H:Matrix J J ℂ)(n:ℕ)(a:J)(x:Fin (n+1)→J):
 edges H (n+1) (Fin.cons a x)=H (x 0) a*edges H n x:=by
  unfold edges;rw [Fin.prod_univ_succ];simp only [Fin.cons_succ,Fin.castSucc_zero,Fin.cons_zero,Fin.castSucc_succ]
theorem edges_append (H:Matrix J J ℂ)(n:ℕ)(a:J)(x:Fin (n+1)→J):
 edges H (n+1) (Fin.snoc x a)=edges H n x*H a (x (Fin.last n)):=by
  unfold edges;rw [Fin.prod_univ_castSucc];simp only [Fin.snoc_castSucc,Fin.succ_castSucc,Fin.succ_last,Fin.snoc_last]
theorem open_prepend (H:Matrix J J ℂ)(n:ℕ)(a x z:J)(q:Fin n→J):
 openPath H (n+1) a z (Fin.cons x q)=H x a*openPath H n x z q:=by
  rw [openPath,←Fin.cons_snoc_eq_snoc_cons];rw [edges_prepend,Fin.cons_zero];rfl
theorem power_sum (H:Matrix J J ℂ)(n:ℕ)(a b:J): (∑q:Fin n→J,openPath H n a b q)=(H^(n+1)) b a:=by
  induction n generalizing a b with
  | zero=>simp [openPath,edges];rw [show (0:Fin 1)=Fin.last 0 by rfl,Fin.snoc_last]
  | succ n ih=>
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1)=>J)) (openPath H (n+1) a b),Fintype.sum_prod_type,pow_succ H (n+1),Matrix.mul_apply]
    apply sum_congr rfl;intro j _
    simp only [Fin.consEquiv_apply,open_prepend,←Finset.mul_sum,ih,mul_comm]
def asTime {n:ℕ}(i:Fin (n+1)):ZMod (n+1):=i
theorem clock_succ {n:ℕ}(i:Fin n):asTime i.castSucc+1=asTime i.succ:=by
  have h:i.val<n:=i.isLt
  apply ZMod.val_injective;rw [ZMod.val_add,ZMod.val_one'' (show n+1≠1 by omega)]
  change (i.val+1)%(n+1)=i.val+1;apply Nat.mod_eq_of_lt;omega
theorem clock_last (n:ℕ):asTime (Fin.last n)+1=0:=by
  cases n with
  | zero=>decide
  | succ n=>
    apply ZMod.val_injective;rw [ZMod.val_add,ZMod.val_one'' (by omega),ZMod.val_zero]
    change (n+1+1)%(n+1+1)=0;exact Nat.mod_self _
theorem periodic_edges (H:Matrix J J ℂ)(n:ℕ)(b:ZMod (n+1)→J):
 (∏t:ZMod (n+1),H (b t) (b (t-1)))=edges H n (fun i=>b (asTime i))*H (b 0) (b (asTime (Fin.last n))):=by
  rw [←Equiv.prod_comp (Equiv.addRight (1:ZMod (n+1)))];simp only [Equiv.coe_addRight,add_sub_cancel_right]
  change (∏i:Fin (n+1),H (b (asTime i+1)) (b (asTime i)))=_
  rw [Fin.prod_univ_castSucc];simp only [clock_succ,clock_last,edges]
theorem cyclic_matrix_trace (H:Matrix J J ℂ)(n:ℕ):
 (∑b:ZMod (n+1)→J,∏t:ZMod (n+1),H (b t) (b (t-1)))=(H^(n+1)).trace:=by
  simp_rw [periodic_edges H n,←edges_append]
  change (∑b:Fin (n+1)→J,edges H (n+1) (Fin.snoc b (b 0)))=_
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1)=>J)) (fun b:Fin (n+1)→J=>edges H (n+1) (Fin.snoc b (b 0))),Fintype.sum_prod_type]
  unfold Matrix.trace Matrix.diag;apply sum_congr rfl;intro i _
  calc _=∑q:Fin n→J,openPath H n i i q:=by
         apply sum_congr rfl;intro q _;simp only [Fin.consEquiv_apply,Fin.cons_zero,←Fin.cons_snoc_eq_snoc_cons,openPath]
       _=_:=power_sum H n i i
#print axioms cyclic_matrix_trace
end LQG.Continuum.HanReflect
