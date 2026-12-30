import LQG.Continuum.SpinInvariantTrace
/-! All-Symⁿ trace index and axes genuinely transported by arbitrary SU₂
frames. The three fundamental Pauli components are reconstructed from
the actual entries (not postulated as a classical random direction). -/
noncomputable section
open Matrix Complex Finset
namespace LQG.Continuum.BoostJet
open LQG.Kinematics.Graph.SpinDiff
def xc (A:Two):ℂ:=A 0 1+A 1 0
def yc (A:Two):ℂ:=I*(A 0 1-A 1 0)
def zc (A:Two):ℂ:=2*A 0 0
def pauliDot (A B:Two):ℂ:=xc A*xc B+yc A*yc B+zc A*zc B
theorem pauli_decomp (A:Two) (h:A.trace=0):
    A=xc A • half .x+yc A • half .y+zc A • half .z:=by
  have d:A 1 1= -A 0 0:=by have:=h;simpa [Matrix.trace,Fin.sum_univ_two,eq_neg_iff_add_eq_zero,add_comm] using this
  ext i j;fin_cases i <;> fin_cases j <;> simp [xc,yc,zc,half,Matrix.smul_apply,d] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
theorem small_addition (n:ℕ) (a b:Two):small n (a+b)=small n a+small n b:=by
  unfold small full;simp only [slot_add,Finset.sum_add_distrib,Matrix.mul_add,Matrix.add_mul]
theorem rep_decomp (n:ℕ) (A:Two) (h:A.trace=0):
    small n A=xc A • J n .x+yc A • J n .y+zc A • J n .z:=by
  conv_lhs=>rw [pauli_decomp A h]
  rw [small_addition,small_addition,small_smul,small_smul,small_smul];rfl
theorem index_form (n:ℕ) (A B:Two) (ha:A.trace=0) (hb:B.trace=0):
    (small n A*small n B).trace=traceUnit n*pauliDot A B:=by
  rw [rep_decomp n A ha,rep_decomp n B hb]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,
    cartesian_trace,Bool.false_eq_true,↓reduceIte,pauliDot];ring
theorem fundamental_pair (A B:Two) (ha:A.trace=0) (hb:B.trace=0):pauliDot A B=2*(A*B).trace:=by
  have da:A 1 1= -A 0 0:=by simpa [Matrix.trace,Fin.sum_univ_two,eq_neg_iff_add_eq_zero,add_comm] using ha
  have db:B 1 1= -B 0 0:=by simpa [Matrix.trace,Fin.sum_univ_two,eq_neg_iff_add_eq_zero,add_comm] using hb
  simp [pauliDot,xc,yc,zc,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,da,db];ring_nf;simp [Complex.I_sq];ring
def transported (q:Two):Two:=q*half .z*qᴴ
theorem axis_traceless (q:Two) (hq:qᴴ*q=1):(transported q).trace=0:=by
  rw [transported,trace_mul_cycle, hq,one_mul];norm_num [half,Matrix.trace,Fin.sum_univ_two]
theorem trace_index (n:ℕ) (A B:Two) (ha:A.trace=0)(hb:B.trace=0):
    (small n A*small n B).trace=(2*traceUnit n)*(A*B).trace:=by rw [index_form n A B ha hb,fundamental_pair A B ha hb];ring
#print axioms rep_decomp
#print axioms trace_index
end LQG.Continuum.BoostJet
