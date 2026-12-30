import LQG.SpinFoam.RepairPhysicalSourceFrameCS
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex LightlikePort Magnetic MeasureTheory Filter
open scoped Matrix ComplexConjugate InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 320000

/-- Actual integrated original source matrix element; μ is the actual
normal measure or any genuine measurable severe cutoff thereof.
The two Integrable hypotheses concern the explicitly constructed
positive projector forms, not a postulated row norm. -/
theorem actual_integrated_source_Cauchy {I:Type*}[Fintype I](a c d:ℕ)(γ:ℝ)
    (B:Frame)(bin:Finset ℕ)(f:L2C)(F G:∀b:ℕ,SrcTag a b c d→Fin (b+1)→I→L2C)
    (hG:∀b t y,Orthonormal ℂ (G b t y))(μ:Measure Frame)(ρ:Frame→ℝ)
    (hρ:∀ᵐX∂μ,0<ρ X ∧ ∃ U V:SU2compact,X⁻¹*B=embed U*cartanFrame (2*ρ X)*embed V)
    (hS:AEStronglyMeasurable (fun X=>sourceScalarAt a c d γ X B bin f F G) μ)
    (hA:Integrable (fun X=>sourceSphericalWeight (ρ X)*inputSq a (magneticInput a γ X f)) μ)
    (hP:Integrable (fun X=>sourceSphericalWeight (ρ X)*sourceFullProbeEnergy a c d γ X bin F) μ):
    Integrable (fun X=>sourceScalarAt a c d γ X B bin f F G) μ ∧
    (∫X,‖sourceScalarAt a c d γ X B bin f F G‖ ∂μ) ≤
      Real.sqrt (2*(1+Real.log ((a+c+d+1:ℕ):ℝ))) *
      (Real.sqrt (∫X,sourceSphericalWeight (ρ X)*inputSq a (magneticInput a γ X f) ∂μ)*
       Real.sqrt (∫X,sourceSphericalWeight (ρ X)*sourceFullProbeEnergy a c d γ X bin F ∂μ)):=by
  let K:ℝ:=2*(1+Real.log ((a+c+d+1:ℕ):ℝ))
  let A(X:Frame):ℝ:=sourceSphericalWeight (ρ X)*inputSq a (magneticInput a γ X f)
  let P(X:Frame):ℝ:=sourceSphericalWeight (ρ X)*sourceFullProbeEnergy a c d γ X bin F
  let S(X:Frame):ℂ:=sourceScalarAt a c d γ X B bin f F G
  have hK:0≤K:=by
    unfold K
    have hlog:0≤Real.log ((a+c+d+1:ℕ):ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤a+c+d+1 by omega))
    linarith
  have hv(X:Frame):0 ≤ inputSq a (magneticInput a γ X f):=by unfold inputSq;positivity
  have hp(X:Frame):0 ≤ sourceFullProbeEnergy a c d γ X bin F:=by
    unfold sourceFullProbeEnergy sourceProbeEnergy
    simp_rw [actualMagneticProjector_energy]
    positivity
  have hAn:∀ᵐX∂μ,0≤A X:=by
    filter_upwards [hρ] with X hX
    exact mul_nonneg (sourceSphericalWeight_nonneg _ hX.1) (hv X)
  have hPn:∀ᵐX∂μ,0≤P X:=by
    filter_upwards [hρ] with X hX
    exact mul_nonneg (sourceSphericalWeight_nonneg _ hX.1) (hp X)
  let a₀(X:Frame):ℝ:=Real.sqrt (A X)
  let p₀(X:Frame):ℝ:=Real.sqrt (P X)
  have haeq:(fun X=>‖a₀ X‖^2)=ᵐ[μ] A:=by
    filter_upwards [hAn] with X hX
    simp [a₀,Real.sq_sqrt hX,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hpeq:(fun X=>‖p₀ X‖^2)=ᵐ[μ] P:=by
    filter_upwards [hPn] with X hX
    simp [p₀,Real.sq_sqrt hX,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have ham:MemLp a₀ 2 μ:=
    (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hA.aestronglyMeasurable)).2 (hA.congr haeq.symm)
  have hpm:MemLp p₀ 2 μ:=
    (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hP.aestronglyMeasurable)).2 (hP.congr hpeq.symm)
  have hi:Integrable (fun X=>Real.sqrt K*(a₀ X*p₀ X)) μ:=
    (MemLp.integrable_mul ham hpm).const_mul _
  have hmajor:∀ᵐX∂μ,‖S X‖≤Real.sqrt K*(a₀ X*p₀ X):=by
    filter_upwards [hρ] with X hX
    obtain ⟨U,V,hUV⟩:=hX.2
    have e:=source_scalar_frame_bound a c d γ (ρ X) hX.1 X B U V hUV bin f F G hG
    let q:=sourceSphericalWeight (ρ X)
    have hq:0≤q:=sourceSphericalWeight_nonneg _ hX.1
    change ‖S X‖≤_
    apply e.trans_eq
    change Real.sqrt (inputSq a (magneticInput a γ X f)*(K*q^2))*
      Real.sqrt (sourceFullProbeEnergy a c d γ X bin F)=_
    have he:inputSq a (magneticInput a γ X f)*(K*q^2)=K*(q*inputSq a (magneticInput a γ X f))*q:=by ring
    rw [he,Real.sqrt_mul (mul_nonneg hK (mul_nonneg hq (hv X))),Real.sqrt_mul hK]
    unfold a₀ p₀ A P
    change _=Real.sqrt K*(Real.sqrt (q*inputSq a (magneticInput a γ X f))*
       Real.sqrt (q*sourceFullProbeEnergy a c d γ X bin F))
    rw [Real.sqrt_mul hq (sourceFullProbeEnergy a c d γ X bin F)]
    ring
  have SI:Integrable S μ:=hi.mono' hS (by simpa using hmajor)
  refine ⟨SI,?_⟩
  have hCS:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
      (ae_of_all μ (fun X=>Real.sqrt_nonneg (A X)))
      (ae_of_all μ (fun X=>Real.sqrt_nonneg (P X)))
      (by simpa using ham) (by simpa using hpm)
  have haeq':(fun X=>a₀ X^(2:ℝ))=ᵐ[μ] A:=by
    filter_upwards [haeq] with X hX
    rw [Real.rpow_two]
    simpa only [Real.norm_of_nonneg (show 0≤a₀ X from Real.sqrt_nonneg _)] using hX
  have hpeq':(fun X=>p₀ X^(2:ℝ))=ᵐ[μ] P:=by
    filter_upwards [hpeq] with X hX
    rw [Real.rpow_two]
    simpa only [Real.norm_of_nonneg (show 0≤p₀ X from Real.sqrt_nonneg _)] using hX
  rw [integral_congr_ae haeq',integral_congr_ae hpeq',←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hCS
  calc
    _ ≤ ∫X,Real.sqrt K*(a₀ X*p₀ X) ∂μ :=
      integral_mono_ae SI.norm hi hmajor
    _ = Real.sqrt K*(∫X,a₀ X*p₀ X ∂μ):=integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hCS (Real.sqrt_nonneg _)

#print axioms actual_integrated_source_Cauchy
end
end LQG.SpinFoam.Edge
