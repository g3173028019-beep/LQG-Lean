import LQG.Continuum.SpinAxisIndex
import LQG.Continuum.SpinFunctorAxis
import LQG.Continuum.BoostMatrixPath
import LQG.Continuum.BoostTraceJets
/-! A corner with an arbitrary, explicitly supplied SU₂ frame, and an
axial strength in that frame. The compressed matrix is the actual
K-conjugate of its one-boost magnetic integral, in the genuine Symⁿ
representation. A rotation insertion uses the corresponding exact
exponential magnetic weights, with no Gaussian damping. -/
noncomputable section
open Matrix Finset Complex
open scoped BigOperators
namespace LQG.Continuum.BoostJet
open LQG.Kinematics.Graph.SpinDiff
open Lightlike.SU2 (spinMat spinMat_mem_unitaryGroup)
structure Insertion where
  q:Lightlike.SU2
  x:ℝ
  boost:Bool
namespace Insertion
def θ (S:Insertion) (g:ℝ):ℝ:= if S.boost then g*S.x else S.x
def damping (S:Insertion):ℝ:=if S.boost then S.x^2 else 0
def axis (S:Insertion) (g:ℝ):Two:=(S.θ g:ℂ) • transported S.q.val
def U (S:Insertion) (n:ℕ):Small n:=spinMat n S.q.val
private theorem qu (S:Insertion):S.q.val*S.q.valᴴ=1 ∧ S.q.valᴴ*S.q.val=1:=by
  have h:=Matrix.specialUnitaryGroup_le_unitaryGroup S.q.property
  exact ⟨Matrix.mem_unitaryGroup_iff.mp h,Matrix.mem_unitaryGroup_iff'.mp h⟩
theorem spin_unit (S:Insertion)(n:ℕ):S.U n*(S.U n)ᴴ=1 ∧ (S.U n)ᴴ*S.U n=1:=by
  have h:=spinMat_mem_unitaryGroup (n:=n) (Matrix.specialUnitaryGroup_le_unitaryGroup S.q.property)
  exact ⟨Matrix.mem_unitaryGroup_iff.mp h,Matrix.mem_unitaryGroup_iff'.mp h⟩
theorem tr_zero (S:Insertion)(g:ℝ):(S.axis g).trace=0:=by simp [axis,trace_smul,axis_traceless _ (qu S).2]
def single (S:Insertion) {n:ℕ} (hn:0<n) (g:ℝ) (k:Fin (n+1)):Path:=
  if S.boost then Path.scaled (corner hn (Nat.lt_succ_iff.mp k.isLt) g) S.x
  else Path.phase (I*mag n k.val*(S.x:ℂ))
def matrixPath (S:Insertion) {n:ℕ} (hn:0<n) (g:ℝ):MP n:=MP.rotate (S.U n) (S.U n)ᴴ (MP.diag (S.single hn g))
theorem components (S:Insertion) {n:ℕ} (hn:0<n) (g:ℝ) (k:Fin (n+1)):
    (S.single hn g k).val 0=1 ∧ (S.single hn g k).v 0=I*(S.θ g:ℂ)*mag n k.val ∧
    (S.single hn g k).cumul= -(S.damping:ℂ)*(leakage n k.val g:ℂ):=by
  have hk:k.val≤n:=Nat.lt_succ_iff.mp k.isLt
  cases hb:S.boost
  · simp [single,θ,damping,hb,Path.cumul,Path.phase];ring
  · simp only [single,θ,damping,hb,↓reduceIte,Path.cumul_scaled]
    have hc:(corner hn hk g).cumul= -(leakage n k.val g:ℂ):=quadratic_loss hk g
    rw [hc];simp [Path.scaled,corner,at_identity hn hk,slope hk,mag];push_cast;ring
theorem lifted_data (S:Insertion) {n:ℕ} (hn:0<n) (g:ℝ):
    (S.matrixPath hn g).val 0=1 ∧ (S.matrixPath hn g).v 0=I • small n (S.axis g) ∧
    (S.matrixPath hn g).lossTrace= -((n:ℂ)+1)*(((n:ℂ)+2)*(1+(g:ℂ)^2)/6)*(S.damping:ℂ):=by
  have du:=S.spin_unit n
  have d0:diagonal (fun k=>(S.single hn g k).val 0)=1:=by simp_rw [(components S hn g _).1];exact Matrix.diagonal_one
  have d1:diagonal (fun k=>(S.single hn g k).v 0)=(I*(S.θ g:ℂ)) • J n .z:=by
    rw [longitudinal_generator,←diagonal_smul];congr 1;funext k;exact (components S hn g k).2.1
  refine ⟨?_,?_,?_⟩
  · change S.U n*diagonal _*(S.U n)ᴴ=1;rw [d0,mul_one,du.1]
  · change S.U n*diagonal _*(S.U n)ᴴ=I • small n (S.axis g)
    rw [d1,Matrix.mul_smul,Matrix.smul_mul,axis,small_smul,smul_smul,
      transported,small_conjugate _ _ _ (qu S).1];rfl
  · rw [matrixPath,MP.cumul_rotate _ _ du.2,MP.cumul_diag]
    simp_rw [(components S hn g _).2.2];rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun k=>(leakage n k g:ℂ))]
    have h:(n:ℂ)+1≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
    have e:∑k ∈range (n+1),(leakage n k g:ℂ)=(((n:ℂ)+2)*(1+(g:ℂ)^2)/6)*((n:ℂ)+1):=(div_eq_iff h).1 (avg_loss n g)
    rw [e];ring
#print axioms lifted_data
end Insertion
end LQG.Continuum.BoostJet
