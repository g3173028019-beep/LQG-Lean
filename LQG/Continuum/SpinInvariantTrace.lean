import LQG.Kinematics.PhysicalSpinCasimir
/-! The invariant bilinear form on the actual all-spin angular generators
(from derivatives of Symⁿ rotations). Trace cyclicity and the Casimir,
rather than an assumed rotational average, fix its absolute normalization. -/
noncomputable section
open Matrix Complex
namespace LQG.Continuum.BoostJet
open LQG.Kinematics.Graph.SpinDiff
private theorem invariant {n:ℕ} (A B C:Small n):
    ((A*B-B*A)*C).trace=(A*(B*C-C*B)).trace:=by
  rw [Matrix.sub_mul,Matrix.mul_sub,trace_sub,trace_sub,Matrix.mul_assoc A B C,
    ←Matrix.mul_assoc A C B, trace_mul_cycle A C B]
private theorem orthogonal {n:ℕ} {A B C:Small n} (h:A*B-B*A=I • C): (C*A).trace=0:=by
  have eq:=invariant A A B
  rw [sub_self,Matrix.zero_mul,trace_zero,h,Matrix.mul_smul,trace_smul,smul_eq_mul] at eq
  rw [trace_mul_comm];exact (mul_eq_zero.mp eq.symm).resolve_left I_ne_zero
private theorem balance {n:ℕ} {A B C:Small n}
    (h:A*B-B*A=I • C) (j:B*C-C*B=I • A): (C*C).trace=(A*A).trace:=by
  have eq:=invariant A B C
  rw [h,j,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at eq
  exact mul_left_cancel₀ I_ne_zero eq

def traceUnit (n:ℕ):ℂ:=((n:ℂ)+1)*n*(n+2)/12
theorem cartesian_trace (n:ℕ) (i j:Cartesian):
    (J n i*J n j).trace= if (match i,j with | .x,.x | .y,.y | .z,.z => true | _,_=>false) then traceUnit n else 0:=by
  have h:=J_cycle n .x .y .z (by simp)
  have j1:=J_cycle n .y .z .x (by simp)
  have k:=J_cycle n .z .x .y (by simp)
  have hz:=orthogonal h;have hx:=orthogonal j1;have hy:=orthogonal k
  have jz:=balance h j1;have jy:=balance k h
  have tr:=congrArg Matrix.trace (casimir_from_rotations n)
  simp only [casimir,trace_add,trace_smul,trace_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one,smul_eq_mul] at tr
  rw [jy,jz] at tr
  have xx:(J n .x*J n .x).trace=traceUnit n:=by unfold traceUnit;linear_combination (norm:=ring) tr/3
  have yy:=jy.trans (jz.trans xx);have zz:=jz.trans xx
  cases i <;> cases j
  · exact xx
  · exact hx
  · exact (trace_mul_comm _ _).trans hz
  · exact (trace_mul_comm _ _).trans hx
  · exact yy
  · exact hy
  · exact hz
  · exact (trace_mul_comm _ _).trans hy
  · exact zz
def gen (n:ℕ) (v:Fin 3→ℝ):Small n:= (v 0:ℂ) • J n .x+(v 1:ℂ) • J n .y+(v 2:ℂ) • J n .z
theorem direction_trace (n:ℕ) (v w:Fin 3→ℝ):
    (gen n v*gen n w).trace=traceUnit n*(∑i:Fin 3,(v i:ℂ)*(w i:ℂ)):=by
  simp only [gen,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,trace_add,trace_smul,
    smul_eq_mul,cartesian_trace,Bool.false_eq_true,↓reduceIte,Fin.sum_univ_three];ring
#print axioms cartesian_trace
#print axioms direction_trace
end LQG.Continuum.BoostJet
