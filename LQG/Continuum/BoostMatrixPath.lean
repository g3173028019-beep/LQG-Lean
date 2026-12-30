import LQG.Continuum.BoostStrandPath
import LQG.Kinematics.SpinCartesianFlux
/-! Entrywise C² matrix curves built from actual magnetic integrals.
For noncommuting corners the second cumulant has a commutator cross
term; this term disappears only after the genuine matrix trace. -/
noncomputable section
open Matrix Finset Complex
namespace LQG.Continuum.BoostJet
open LQG.Kinematics.Graph.SpinDiff
structure MP (n:ℕ) where
  val:ℝ→Small n
  v:ℝ→Small n
  a:ℝ→Small n
  d:∀r i j,HasDerivAt (fun t=>val t i j) (v r i j) r
  dd:∀r i j,HasDerivAt (fun t=>v t i j) (a r i j) r
namespace MP
variable {n:ℕ}
private theorem prod_der {F G:ℝ→Small n} {A B:Small n} (r:ℝ)
    (df:∀i j,HasDerivAt (fun t=>F t i j) (A i j) r)
    (dg:∀i j,HasDerivAt (fun t=>G t i j) (B i j) r) (i j:Fin (n+1)):
    HasDerivAt (fun t=>(F t*G t) i j) ((A*G r+F r*B) i j) r:=by
  simpa only [Matrix.mul_apply,Matrix.add_apply,Pi.mul_apply,Finset.sum_add_distrib] using
    HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(df i k).mul (dg k j))
def mul (P Q:MP n):MP n where
  val r:=P.val r*Q.val r
  v r:=P.v r*Q.val r+P.val r*Q.v r
  a r:=(P.a r*Q.val r+P.v r*Q.v r)+(P.v r*Q.v r+P.val r*Q.a r)
  d r:=prod_der r (P.d r) (Q.d r)
  dd r i j:=(prod_der r (P.dd r) (Q.d r) i j).add (prod_der r (P.d r) (Q.dd r) i j)
def diag (P:Fin (n+1)→Path):MP n where
  val r:=diagonal (fun k=>(P k).val r)
  v r:=diagonal (fun k=>(P k).v r)
  a r:=diagonal (fun k=>(P k).a r)
  d r i j:=by by_cases h:i=j
              · subst j;simpa only [diagonal_apply_eq] using (P i).d r
              · simp only [diagonal_apply_ne _ h];exact hasDerivAt_const _ _
  dd r i j:=by by_cases h:i=j
               · subst j;simpa only [diagonal_apply_eq] using (P i).dd r
               · simp only [diagonal_apply_ne _ h];exact hasDerivAt_const _ _
def rotate (Q R:Small n) (P:MP n):MP n where
  val r:=Q*P.val r*R
  v r:=Q*P.v r*R
  a r:=Q*P.a r*R
  d r i j:=by
    have h (k l):HasDerivAt (fun t=>(Q*P.val t) k l) ((Q*P.v r) k l) r:=
      HasDerivAt.fun_sum (u:=Finset.univ) (fun z _=>(P.d r z l).const_mul (Q k z))
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun z _=>(h i z).mul_const (R z j))
  dd r i j:=by
    have h (k l):HasDerivAt (fun t=>(Q*P.v t) k l) ((Q*P.a r) k l) r:=
      HasDerivAt.fun_sum (u:=Finset.univ) (fun z _=>(P.dd r z l).const_mul (Q k z))
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun z _=>(h i z).mul_const (R z j))
def lossTrace (P:MP n):ℂ:=(P.a 0-P.v 0*P.v 0).trace
theorem cumul_mul (P Q:MP n) (hp:P.val 0=1) (hq:Q.val 0=1):
    (mul P Q).lossTrace=P.lossTrace+Q.lossTrace:=by
  simp only [lossTrace,mul,hp,hq,Matrix.one_mul,Matrix.mul_one,Matrix.mul_add,Matrix.add_mul,
    trace_sub,trace_add];rw [trace_mul_comm (Q.v 0) (P.v 0)];ring
theorem cumul_rotate (Q R:Small n) (h:R*Q=1) (P:MP n):
    (rotate Q R P).lossTrace=P.lossTrace:=by
  have h1(E:Small n):(Q*E*R).trace=E.trace:=by rw [trace_mul_cycle,h,one_mul]
  have h2(E:Small n):Q*E*R*(Q*E*R)=Q*(E*E)*R:=by
    calc _=Q*E*(R*Q)*E*R:=by simp only [Matrix.mul_assoc]
         _=_:=by rw [h,Matrix.mul_one,Matrix.mul_assoc Q E E]
  simp only [lossTrace,rotate,trace_sub,h2,h1]
theorem cumul_diag (P:Fin (n+1)→Path):(diag P).lossTrace=∑i:Fin (n+1),(P i).cumul:=by
  simp [lossTrace,diag,Matrix.diagonal_mul_diagonal,Matrix.trace,Path.cumul,pow_two]
#print axioms cumul_mul
#print axioms cumul_rotate
end MP
end LQG.Continuum.BoostJet
