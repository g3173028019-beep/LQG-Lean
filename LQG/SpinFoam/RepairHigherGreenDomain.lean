import LQG.SpinFoam.RepairHigherGreenTrace
namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory Filter Real Set LightlikePort CompactCarrierChart
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 250000

lemma boostedMagRaw_full_bound(n:ℕ)(p R:ℝ)(k:MagIx n)(z:ℂ):
    ‖boostedMagRaw n p R k z‖≤
      chartMagNorm n k/(Real.exp R+Real.exp (-R)*‖z‖^2):=by
  unfold boostedMagRaw
  have hx:0<Real.exp (R/2):=exp_pos _
  have hm:‖mult (n:ℤ) p (Real.exp (R/2):ℂ)‖=Real.exp (-R):=by
    rw [norm_mult _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),norm_real,Real.norm_eq_abs,abs_of_pos hx,
      ←Real.exp_nat_mul,←Real.exp_neg]
    congr 1
    ring
  rw [norm_mul,hm,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤chartMagNorm n k from Real.sqrt_nonneg _)]
  have e:‖(Real.exp (-R):ℂ)*z‖^2=Real.exp (-2*R)*‖z‖^2:=by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_pow,←Real.exp_nat_mul]
    ring_nf
  have h:=rawMag_bound n p k ((Real.exp (-R):ℂ)*z)
  rw [e] at h
  calc
    _≤Real.exp (-R)*(chartMagNorm n k*(1+Real.exp (-2*R)*‖z‖^2)⁻¹):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) (exp_pos _).le
    _=_:=by
      have he:Real.exp R*Real.exp (-R)=1:=by rw [←Real.exp_add];simp
      have he2:Real.exp (-R)*Real.exp (-R)=Real.exp (-2*R):=by rw [←Real.exp_add];congr 1;ring
      field_simp
      rw [show -(R*2)=-2*R by ring,←he2]
      linear_combination chartMagNorm n k*(he)

lemma higher_trace_integrand_full_bound(n l:ℕ)(γ R:ℝ)(i j:Fin (l+1))(k:MagIx n)(z:ℂ):
    ‖higherTraceIntegrand n l γ R i j k z‖≤
      (Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi*chartMagNorm n k)*bareChartMass R z:=by
  unfold higherTraceIntegrand
  rw [norm_mul,Complex.norm_conj,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hL:=rawCompact_bound l (γ*((n:ℝ)/2)) i j z
  have hR:=boostedMagRaw_full_bound n (γ*((n:ℝ)/2)) R k z
  calc
    _≤(Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi*(1+‖z‖^2)⁻¹)*
      (chartMagNorm n k/(Real.exp R+Real.exp (-R)*‖z‖^2)):=
      mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hR (norm_nonneg _) (by positivity)
    _=_:=by
      unfold bareChartMass
      rw [unitChartSize,cartanChartSize,div_eq_mul_inv,_root_.mul_inv_rev]
      ring

/-- Actual all-rapidity finite higher-K matrix coefficient envelope.
The coefficient is the original unitary principal matrix element,
including its full chart-dependent phase, not only a radial surrogate. -/
theorem higher_trace_full_spherical_bound(n l:ℕ)(γ R:ℝ)(hR:0<R)(i j:Fin (l+1))(k:MagIx n):
    ‖⟪chartColumn l (γ*((n:ℝ)/2)) i j,translatedMagnetic n γ (cartanFrame R) k⟫_ℂ‖≤
      (Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi*chartMagNorm n k)*Real.pi*phiRadial R:=by
  rw [higher_trace_integral]
  have hI:Integrable (bareChartMass R) :=by
    have he(z:ℂ):bareChartMass R z=pairMass 1 (cartanFrame R) z:=by
      simp only [bareChartMass,pairMass,←frame_length_form]
    rw [show bareChartMass R=pairMass 1 (cartanFrame R) from funext he]
    exact frame_pair_integrable 1 (cartanFrame R)
  have hB:Integrable (fun z:ℂ=>(Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi*chartMagNorm n k)*bareChartMass R z):=hI.const_mul _
  have hM:Measurable (higherTraceIntegrand n l γ R i j k):=by
    unfold higherTraceIntegrand
    exact (((continuous_const.mul (rawColumn_cont l (γ*((n:ℝ)/2)) i j)).star).mul
      (boostedMagRaw_contZ n (γ*((n:ℝ)/2)) R k)).measurable
  have hE:Integrable (higherTraceIntegrand n l γ R i j k):=
    hB.mono' hM.aestronglyMeasurable (ae_of_all volume (higher_trace_integrand_full_bound n l γ R i j k))
  calc
    _≤∫z:ℂ,‖higherTraceIntegrand n l γ R i j k z‖:=norm_integral_le_integral_norm _
    _≤_:=by
      have H:=integral_mono hE.norm hB (higher_trace_integrand_full_bound n l γ R i j k)
      rw [integral_const_mul,cartan_mass_nonzero hR.ne'] at H
      unfold phiRadial
      simpa only [mul_assoc] using H

def higherTraceConst(n l:ℕ):ℝ:=
  ∑i:Fin (l+1),∑k:MagIx n,
      (Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi*chartMagNorm n k*Real.pi)^2

theorem higher_green_trace_bound(n l:ℕ)(γ R:ℝ)(hR:0<R)(j:Fin (l+1)):
    higherGreenTrace n l γ j R≤higherTraceConst n l*phiRadial R^2:=by
  unfold higherGreenTrace higherTraceConst
  simp_rw [actualMagneticProjector_energy,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro k _
  have e:=higher_trace_full_spherical_bound n l γ R hR i j k
  have hc:0≤Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi*chartMagNorm n k*Real.pi:=
    mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) Real.pi_pos.le
  rw [←mul_pow]
  have he:‖⟪translatedMagnetic n γ (cartanFrame R) k,chartColumn l (γ*((n:ℝ)/2)) i j⟫_ℂ‖=
    ‖⟪chartColumn l (γ*((n:ℝ)/2)) i j,translatedMagnetic n γ (cartanFrame R) k⟫_ℂ‖:=by
    rw [←inner_conj_symm (𝕜:=ℂ) (chartColumn l (γ*((n:ℝ)/2)) i j)
      (translatedMagnetic n γ (cartanFrame R) k),Complex.norm_conj]
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) e 2

/-- Actual all-higher-spin finite chart traces are integrable in the
Green radial weight; this is a genuine dense K-finite form-domain
input for the old adjacent recurrence, not an assumed integrability. -/
theorem higher_green_trace_integrable(n l:ℕ)(γ:ℝ)(j:Fin (l+1)):
    IntegrableOn (fun R:ℝ=>Real.exp (-R)*Real.sinh R*higherGreenTrace n l γ j R) (Set.Ioi 0):=by
  have hC:0≤higherTraceConst n l:=by unfold higherTraceConst;positivity
  have hI:IntegrableOn (fun R:ℝ=>higherTraceConst n l*(2*Real.exp ((-1/2:ℝ)*R))) (Set.Ioi 0):=
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0).const_mul 2).const_mul _
  apply hI.mono' (((Real.continuous_exp.comp continuous_neg).mul Real.continuous_sinh).mul
    (higherGreenTrace_cont n l γ j)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with R hR
  have hpos:0≤higherGreenTrace n l γ j R:=by unfold higherGreenTrace;simp_rw [actualMagneticProjector_energy];positivity
  have hs:0<Real.sinh R:=Real.sinh_pos_iff.mpr hR
  have hbound:=higher_green_trace_bound n l γ R hR j
  change ‖Real.exp (-R)*Real.sinh R*higherGreenTrace n l γ j R‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hs.le) hpos)]
  calc
    _≤Real.exp (-R)*Real.sinh R*(higherTraceConst n l*phiRadial R^2):=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _=higherTraceConst n l*(Real.exp (-R)*(R^2/Real.sinh R)):=by unfold phiRadial;field_simp [hs.ne']
    _≤higherTraceConst n l*(Real.exp (-R)*R):=by
      apply mul_le_mul_of_nonneg_left _ hC
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply (div_le_iff₀ hs).2
      have h:=Real.self_le_sinh_iff.mpr hR.le
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hR.le]
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ hC
      have h:R≤2*Real.exp (R/2):=by linarith [Real.add_one_le_exp (R/2)]
      calc _≤Real.exp (-R)*(2*Real.exp (R/2)):=mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
           _=_:=by rw [←mul_assoc,mul_comm (Real.exp (-R)) 2,mul_assoc,←Real.exp_add];congr 2;ring

#print axioms higher_trace_full_spherical_bound
#print axioms higher_green_trace_integrable
end
end LQG.SpinFoam.Magnetic
