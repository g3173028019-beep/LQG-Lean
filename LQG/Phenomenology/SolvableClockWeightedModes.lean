import LQG.Phenomenology.SolvableClockSpectralMultiplier

/-! # The volume modes as actual orthonormal vectors of weighted L²
The polynomial moments and their equal-clock Kronecker table are
verified directly. Neither orthogonality nor the transition matrix is
put into a physical clock structure as an axiom. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Dilution LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.SpectralDomain
open Complex Real MeasureTheory Filter Set Polynomial
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
noncomputable section

private theorem wm:Measurable (fun k=>ENNReal.ofReal (firstWeight k)):=by unfold firstWeight;fun_prop
private theorem wt:∀ᵐ k ∂(volume.restrict (Ioi (0:ℝ))),ENNReal.ofReal (firstWeight k)<⊤:=Eventually.of_forall fun _=>ENNReal.ofReal_lt_top

theorem weighted_integral (f:ℝ→ℂ):(∫k,f k ∂physicalMeasure)=∫k in Ioi (0:ℝ),(firstWeight k:ℂ)*f k:=by
  rw [physicalMeasure,integral_withDensity_eq_integral_toReal_smul wm wt];apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [ENNReal.toReal_ofReal (weight_pos hk).le,Complex.real_smul]

theorem mode_mem (j:ℕ):MemLp (modal (statePoly j)) 2 physicalMeasure:=by
  apply (memLp_two_iff_integrable_sq_norm (by unfold modal;fun_prop)).mpr
  rw [physicalMeasure,integrable_withDensity_iff wm wt]
  apply ((unitary_int (statePoly j*statePoly j) 0).norm).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [ENNReal.toReal_ofReal (weight_pos hk).le];simp only [lineU,modal,branch,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,eval_mul,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk)];ring

def eigenmode (j:ℕ):Spe:=(mode_mem j).toLp _

theorem exact_row (j i:ℕ)(s:ℝ):inner ℂ (eigenmode j) (twist s (eigenmode i))=transition i j s:=by
  rw [L2.inner_def]
  calc _=∫k,branch s k*modal (statePoly i) k*modal (statePoly j) k ∂physicalMeasure:=by
          apply integral_congr_ae
          filter_upwards [twistLin_ae s (eigenmode i),(mode_mem i).coeFn_toLp,(mode_mem j).coeFn_toLp] with k ht hi hj
          have h1:eigenmode i k=modal (statePoly i) k:=hi
          have h2:eigenmode j k=modal (statePoly j) k:=hj
          rw [RCLike.inner_apply,h2,show twist s (eigenmode i) k=branch s k*eigenmode i k from ht,h1]
          unfold modal;simp
       _=schKernel (statePoly i*statePoly j) s:=by
          rw [weighted_integral];unfold schKernel;apply setIntegral_congr_fun measurableSet_Ioi
          intro k _;simp only [lineU,modal,eval_mul,ofReal_mul];ring
       _=_:=connect_wave _ _

theorem modes_orthonormal:Orthonormal ℂ eigenmode:=by
  rw [orthonormal_iff_ite];intro i j
  rw [←twist_zero (eigenmode j),exact_row,equal_clock_table]
  simp [kronecker,eq_comm]

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.modes_orthonormal
