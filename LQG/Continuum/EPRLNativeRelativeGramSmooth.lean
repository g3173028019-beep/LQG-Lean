import LQG.Continuum.EPRLOriginalRealLoss
import LQG.SpinFoam.InvariantNormalArea
namespace LQG.Continuum.EPRLNativeSelectedRatio
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open Complex Filter Matrix
open scoped Topology Matrix ComplexConjugate
set_option maxHeartbeats 300000
lemma inverse_frame_C2 {X:ℝ→Frame} (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0) :
    ∀ a b,ContDiffAt ℝ 2 (fun t=>(X t)⁻¹.val a b) 0 := by
  intro a b
  fin_cases a <;> fin_cases b
  · simpa [Matrix.SpecialLinearGroup.coe_inv,adjugate_fin_two] using hX 1 1
  · simpa [Matrix.SpecialLinearGroup.coe_inv,adjugate_fin_two] using (hX 0 1).neg
  · simpa [Matrix.SpecialLinearGroup.coe_inv,adjugate_fin_two] using (hX 1 0).neg
  · simpa [Matrix.SpecialLinearGroup.coe_inv,adjugate_fin_two] using hX 0 0
lemma matrix_mul_C2 {A B:ℝ→Mat2}
    (hA:∀ a b,ContDiffAt ℝ 2 (fun t=>A t a b) 0)
    (hB:∀ a b,ContDiffAt ℝ 2 (fun t=>B t a b) 0) :
    ∀ a b,ContDiffAt ℝ 2 (fun t=>(A t*B t) a b) 0 := by
  intro a b
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hA a 0).mul (hB 0 b)).add ((hA a 1).mul (hB 1 b))
lemma relative_gram_C2 {X Y:ℝ→Frame}
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hY:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y t).val a b) 0) :
    ∀ a b,ContDiffAt ℝ 2 (fun t=>boostGram ((X t)⁻¹*(Y t)) a b) 0 := by
  let G:ℝ→Mat2:=fun t=>((X t)⁻¹*(Y t)).val
  have hG:∀ a b,ContDiffAt ℝ 2 (fun t=>G t a b) 0 := matrix_mul_C2 (inverse_frame_C2 hX) hY
  have hAdj:∀ a b,ContDiffAt ℝ 2 (fun t=>(G t)ᴴ a b) 0 := by
    intro a b
    exact Complex.conjCLE.contDiff.contDiffAt.comp 0 (hG b a)
  exact matrix_mul_C2 hG hAdj

theorem relative_cosh_C2 {X Y:ℝ→Frame}
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hY:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y t).val a b) 0) :
    ContDiffAt ℝ 2 (fun t=>coshBetween (X t) (Y t)) 0 := by
  have hH:=relative_gram_C2 hX hY
  unfold coshBetween
  simp only [Matrix.trace_fin_two]
  exact (Complex.reCLM.contDiff.contDiffAt.comp 0 ((hH 0 0).add (hH 1 1))).div_const 2


#print axioms inverse_frame_C2
#print axioms relative_gram_C2
#print axioms relative_cosh_C2
end
end LQG.Continuum.EPRLNativeSelectedRatio
