import LQG.Continuum.BoostRotated
/-! Non-collinear projected Lorentzian face Hessian. Each entry is a
true, independently frame-rotated compressed boost or compact transport.
No commutativity of successive directions. Works for any finite word;
four corners alternating with four rotations give Han (1),(14) at an
identity background. R is an actual common small-field scale. -/
noncomputable section
open Matrix Finset Complex
namespace LQG.Continuum.BoostJet
open LQG.Kinematics.Graph.SpinDiff
def matrixWord {n:ℕ} (hn:0<n) (g:ℝ):List Insertion→MP n
  | []=>MP.diag (fun _=>Path.phase 0)
  | s::ss=>MP.mul (s.matrixPath hn g) (matrixWord hn g ss)
def sumAxis (g:ℝ) (xs:List Insertion):Two:=(xs.map (fun s=>s.axis g)).sum
def sumDamping (xs:List Insertion):ℝ:=(xs.map Insertion.damping).sum
theorem all_axes_traceless (g:ℝ) (xs:List Insertion):(sumAxis g xs).trace=0:=by
  induction xs with
  | nil=>simp [sumAxis]
  | cons s xs ih=>simpa [sumAxis,trace_add,s.tr_zero g] using ih
private theorem small0 (n:ℕ):small n 0=0:=by
  have h:=small_smul n (0:ℂ) (half .z);simpa using h
theorem word_data {n:ℕ} (hn:0<n) (g:ℝ) (xs:List Insertion):
    (matrixWord hn g xs).val 0=1 ∧ (matrixWord hn g xs).v 0=I • small n (sumAxis g xs) ∧
    (matrixWord hn g xs).lossTrace= -((n:ℂ)+1)*(((n:ℂ)+2)*(1+(g:ℂ)^2)/6)*(sumDamping xs:ℂ):=by
  induction xs with
  | nil=>simp [matrixWord,MP.diag,Path.phase,sumAxis,sumDamping,small0,MP.lossTrace]
  | cons s xs ih=>
    obtain ⟨v,d,j⟩:=s.lifted_data hn g
    rw [matrixWord];refine ⟨by simp [MP.mul,v,ih.1],?_,?_⟩
    · simp only [MP.mul,v,d,ih.1,ih.2.1,one_mul,mul_one,sumAxis,List.map_cons,List.sum_cons,small_addition,smul_add]
    · rw [MP.cumul_mul _ _ v ih.1,j,ih.2.2];simp [sumDamping];push_cast;ring

def wordTrace {n:ℕ} (hn:0<n) (g:ℝ)(xs:List Insertion):Path where
  val r:=((matrixWord hn g xs).val r).trace/((n:ℂ)+1)
  v r:=((matrixWord hn g xs).v r).trace/((n:ℂ)+1)
  a r:=((matrixWord hn g xs).a r).trace/((n:ℂ)+1)
  d r:=(HasDerivAt.fun_sum (u:=univ) (fun k _=>(matrixWord hn g xs).d r k k)).div_const _
  dd r:=(HasDerivAt.fun_sum (u:=univ) (fun k _=>(matrixWord hn g xs).dd r k k)).div_const _

theorem noncommutative_face_hessian {n:ℕ} (hn:0<n) (g:ℝ)(xs:List Insertion):
    (wordTrace hn g xs).a 0= -((n:ℂ)*(n+2)/12)*pauliDot (sumAxis g xs) (sumAxis g xs)
      -(((n:ℂ)+2)*(1+(g:ℂ)^2)/6)*(sumDamping xs:ℂ):=by
  obtain ⟨_,v,h⟩:=word_data hn g xs
  let A:=sumAxis g xs
  have tr:=all_axes_traceless g xs
  unfold MP.lossTrace at h;rw [trace_sub,v,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,index_form n A A tr tr] at h
  have hn':(n:ℂ)+1≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  change ((matrixWord hn g xs).a 0).trace/((n:ℂ)+1)=_
  apply (div_eq_iff hn').2
  dsimp [traceUnit,A] at h
  linear_combination (norm:=(ring_nf;simp [Complex.I_sq] <;> ring)) h
#print axioms word_data
#print axioms noncommutative_face_hessian
end LQG.Continuum.BoostJet
