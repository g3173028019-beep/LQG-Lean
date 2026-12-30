import LQG.Continuum.MatrixDistribution
/-! Full matrix-group tests distinguish the two central distributions, including
the parity sequence. No restriction to class functions at either center. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph Angular CenterResidue

theorem torus_pi : torusExp Real.pi=Lightlike.SU2.negOne := by
  apply Subtype.ext;change (Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) ℂ)=Matrix.diagonal _
  apply congrArg Matrix.diagonal
  ext i;fin_cases i <;> simp [Complex.exp_pi_mul_I]

theorem neg_central (g:SU2) : g*Lightlike.SU2.negOne*g⁻¹=Lightlike.SU2.negOne := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (g.val*Lightlike.SU2.negOne.val)=Lightlike.SU2.negOne.val*g.val
  rw [Lightlike.SU2.negOne_coe];simp

theorem boundary_neg (φ:SU2→ℝ) :
    classAverage φ (torusExp (arccos (-1)))=φ Lightlike.SU2.negOne := by
  simp [arccos_neg_one,torus_pi,classAverage,neg_central]

theorem actual_two_center_law {t:ℝ} (ht:t∈band) {φ:SU2→ℝ} (hf:Continuous φ) :
    Tendsto (fun m:ℕ=>scale m*response (t^3/4) m φ -
      sqrt (2/Real.pi)*(φ 1+(-1:ℝ)^m*eta t*φ Lightlike.SU2.negOne)) atTop (𝓝 0) := by
  have h:=physical_haar_asymptotic (g:=fun x=>classAverage φ (torusExp (arccos x))) ht
    ((continuous_classAverage hf).comp (continuous_torusExp.comp continuous_arccos))
  simpa only [boundary_one,boundary_neg,reduce_response _ _ hf] using h

theorem actual_identity_delta_exists :
    ∃ l:ℝ,(5373215/10000000:ℝ)<l ∧ l<(5373341/10000000:ℝ) ∧
      ∀ φ:SU2→ℝ,Continuous φ→Tendsto (fun m:ℕ=>groupExpectation l m φ) atTop (𝓝 (φ 1)) := by
  obtain ⟨t,ht,h0,hl,hu⟩:=balanced_exists
  exact ⟨t^3/4,hl,hu,fun _ hf=>balanced_matrix_limit ht h0 hf⟩
#print axioms actual_two_center_law
#print axioms actual_identity_delta_exists
end LQG.Continuum.MatrixClass
