import LQG.SpinFoam.MelonLocalAbelFourierLimit

/-! Attach the conditional regular Fourier coefficient limit to the
actual Gauss-reduced physical melon integrand. At q<1 the original
cube-spin majorant justifies each localized chart sum/integral
exchange. After phase integration, the checked chart degree bound
and 26th derivative coefficient decay imply a finite q↑1 limit
of the sum of the four localized rational sectors.

Important: the Ward projection establishing rank support of the full
graph occurred before localization. This is a localized partition
of the globally support-resummed integrand, NOT a claim that
rank-zero terms vanish in an arbitrary compact local cut of the
unprojected Haar integral. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Filter Finset Set
open scoped Topology
noncomputable section

lemma apex_spin_injective : Function.Injective apexSpinLabel := by
  intro m n h
  have H : chartSpin (disjointChartEquiv (.inl m))=chartSpin (disjointChartEquiv (.inl n)) := h
  exact Sum.inl_injective (disjointChartEquiv.injective (chart_injective H))

lemma positive_spin_injective (s : Fin 3) : Function.Injective (positiveSpinLabel s) := by
  intro m n h
  have H : chartSpin (disjointChartEquiv (.inr (s,m)))=
      chartSpin (disjointChartEquiv (.inr (s,n))) := h
  exact congrArg Prod.snd (Sum.inr_injective (disjointChartEquiv.injective (chart_injective H)))

def restrictedModeIntegrand (q γ : ℝ) (χ : XY→ℂ) (n : Spins) (t : XY) : ℂ :=
  χ t*physicalSpinMonomial (fun e=>(q:ℂ)*returnPhase γ t e) n

lemma restricted_mode_meas (q γ : ℝ) (χ : XY→ℂ) (hc : Measurable χ) (n : Spins) :
    Measurable (restrictedModeIntegrand q γ χ n) := by
  unfold restrictedModeIntegrand
  simp only [physical_monomial_eq]
  exact hc.mul (Finset.measurable_prod univ (fun e _=>measurable_const.mul
    ((measurable_const.mul (returned_meas γ e)).pow_const _)))

lemma restricted_mode_bound (q γ : ℝ) (q0:0≤q) (χ : XY→ℂ) (n : Spins) (t : XY) :
    ‖restrictedModeIntegrand q γ χ n t‖≤‖χ t‖*major q n := by
  unfold restrictedModeIntegrand
  rw [norm_mul,physical_monomial_eq]
  exact mul_le_mul_of_nonneg_left
    (product_bound3 q q0 (returnPhase γ t) (return_contraction γ t) n) (norm_nonneg _)

lemma restricted_mode_integral (q γ : ℝ) (χ : XY→ℂ) (n : Spins) :
    (∫t,restrictedModeIntegrand q γ χ n t ∂V)=
      damp q n*localizedWeightedMode γ χ n := by
  unfold restrictedModeIntegrand localizedWeightedMode localizedModeCoeff
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [physical_monomial_eq,damp,cubicDimWeight,faceMonomial,
    mul_pow,Finset.prod_mul_distrib,Complex.ofReal_prod,Complex.ofReal_pow,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  ring

/-- Generic localized chart Fubini with the actual physical
spin-majorant and injective chart support indexing. -/
theorem restricted_mode_exchange {d : ℕ} (q γ : ℝ) (q0 : 0≤q) (q1 : q<1)
    (χ : XY→ℂ) (hc : Measurable χ) (hI : Integrable χ V)
    (L : (Fin d→ℕ)→Spins) (inj : Function.Injective L)
    (G : XY→ℂ)
    (P : ∀t,HasSum (fun m:Fin d→ℕ=>restrictedModeIntegrand q γ χ (L m) t) (χ t*G t)) :
    HasSum (fun m:Fin d→ℕ=>damp q (L m)*localizedWeightedMode γ χ (L m))
      (∫t,χ t*G t ∂V) := by
  have B : Summable (fun m:Fin d→ℕ=>major q (L m)) :=
    (major_sum q q0 q1).comp_injective inj
  have E:Integrable (fun t=>‖χ t‖) V := hI.norm
  have H:=hasSum_integral_of_dominated_convergence
    (fun m:Fin d→ℕ=>fun t:XY=>‖χ t‖*major q (L m))
    (fun m=>(restricted_mode_meas q γ χ hc (L m)).aestronglyMeasurable)
    (fun m=>ae_of_all _ (restricted_mode_bound q γ q0 χ (L m)))
    (ae_of_all _ (fun t=>B.mul_left ‖χ t‖)) (by
      simp_rw [tsum_mul_left]
      exact E.mul_const _) (ae_of_all _ P)
  simpa only [restricted_mode_integral] using H

def apexLocalizedKernel (q γ : ℝ) (t : XY) : ℂ :=
  sectorRational (fun _=>0) apexA (multiplier (fun e=>(q:ℂ)*returnPhase γ t e) apexA)

def positiveLocalizedKernel (q γ : ℝ) (s : Fin 3) (t : XY) : ℂ :=
  faceMonomial (fun e=>(q:ℂ)*returnPhase γ t e) (sectorC s)*
    sectorRational (sectorC s) (sectorA s)
      (multiplier (fun e=>(q:ℂ)*returnPhase γ t e) (sectorA s))

lemma localized_return_strict (q γ : ℝ) (q0 : 0≤q) (q1 : q<1) (t : XY) (e : Internal) :
    ‖(q:ℂ)*returnPhase γ t e‖<1 := by
  rw [norm_mul,norm_real,Real.norm_of_nonneg q0]
  exact (mul_le_of_le_one_right q0 (return_contraction γ t e)).trans_lt q1

theorem restricted_apex_series (q γ : ℝ) (q0 : 0≤q) (q1 : q<1)
    (χ : XY→ℂ) (hc : Measurable χ) (hI : Integrable χ V) :
    localizedAbelSeries γ q χ apexSpinLabel=∫t,χ t*apexLocalizedKernel q γ t ∂V := by
  unfold localizedAbelSeries
  apply (restricted_mode_exchange q γ q0 q1 χ hc hI apexSpinLabel apex_spin_injective
    (apexLocalizedKernel q γ) ?_).tsum_eq
  intro t
  exact (apex_rational (fun e=>(q:ℂ)*returnPhase γ t e)
    (localized_return_strict q γ q0 q1 t)).mul_left (χ t)

theorem restricted_positive_series (q γ : ℝ) (q0 : 0≤q) (q1 : q<1) (s : Fin 3)
    (χ : XY→ℂ) (hc : Measurable χ) (hI : Integrable χ V) :
    localizedAbelSeries γ q χ (positiveSpinLabel s)=∫t,χ t*positiveLocalizedKernel q γ s t ∂V := by
  unfold localizedAbelSeries
  apply (restricted_mode_exchange q γ q0 q1 χ hc hI (positiveSpinLabel s) (positive_spin_injective s)
    (positiveLocalizedKernel q γ s) ?_).tsum_eq
  intro t
  exact (positive_sector_rational (fun e=>(q:ℂ)*returnPhase γ t e)
    (localized_return_strict q γ q0 q1 t) s).mul_left (χ t)

lemma restricted_apex_integrable (q γ : ℝ) (q0:0≤q) (q1:q<1) (χ:XY→ℂ)
    (hc:Measurable χ) (hI:Integrable χ V) :
    Integrable (fun t=>χ t*apexLocalizedKernel q γ t) V := by
  have B : Summable (fun m:Fin 4→ℕ=>major q (apexSpinLabel m)) :=
    (major_sum q q0 q1).comp_injective apex_spin_injective
  have H(t:XY):HasSum (fun m:Fin 4→ℕ=>restrictedModeIntegrand q γ χ (apexSpinLabel m) t)
      (χ t*apexLocalizedKernel q γ t) :=
    (apex_rational _ (localized_return_strict q γ q0 q1 t)).mul_left (χ t)
  have M : Measurable (fun t=>χ t*apexLocalizedKernel q γ t) := by
    unfold apexLocalizedKernel
    exact hc.mul (sector_rational_meas _ _ _ (radial_multiplier_meas q γ apexA))
  apply (hI.norm.mul_const (∑'m:Fin 4→ℕ,major q (apexSpinLabel m))).mono' M.aestronglyMeasurable
  apply ae_of_all
  intro t
  exact (norm_tsum_le_tsum_norm ((H t).summable.norm)).trans
    ((Summable.tsum_le_tsum (fun m=>restricted_mode_bound q γ q0 χ (apexSpinLabel m) t)
      (H t).summable.norm (B.mul_left ‖χ t‖)).trans_eq (tsum_mul_left.symm))

lemma restricted_positive_integrable (q γ : ℝ) (q0:0≤q) (q1:q<1) (s:Fin 3)
    (χ:XY→ℂ) (hc:Measurable χ) (hI:Integrable χ V) :
    Integrable (fun t=>χ t*positiveLocalizedKernel q γ s t) V := by
  have B : Summable (fun m:Fin 6→ℕ=>major q (positiveSpinLabel s m)) :=
    (major_sum q q0 q1).comp_injective (positive_spin_injective s)
  have H(t:XY):HasSum (fun m:Fin 6→ℕ=>restrictedModeIntegrand q γ χ (positiveSpinLabel s m) t)
      (χ t*positiveLocalizedKernel q γ s t) :=
    (positive_sector_rational _ (localized_return_strict q γ q0 q1 t) s).mul_left (χ t)
  have M : Measurable (fun t=>χ t*positiveLocalizedKernel q γ s t) := by
    unfold positiveLocalizedKernel
    apply hc.mul
    refine Measurable.mul ?_ (sector_rational_meas _ _ _ (radial_multiplier_meas q γ (sectorA s)))
    unfold faceMonomial
    exact Finset.measurable_prod _ (fun e _=>((measurable_const.mul (returned_meas γ e))).pow_const _)
  apply (hI.norm.mul_const (∑'m:Fin 6→ℕ,major q (positiveSpinLabel s m))).mono' M.aestronglyMeasurable
  apply ae_of_all
  intro t
  exact (norm_tsum_le_tsum_norm ((H t).summable.norm)).trans
    ((Summable.tsum_le_tsum (fun m=>restricted_mode_bound q γ q0 χ (positiveSpinLabel s m) t)
      (H t).summable.norm (B.mul_left ‖χ t‖)).trans_eq (tsum_mul_left.symm))

theorem restricted_cut_series (q γ : ℝ) (q0:0≤q) (q1:q<1)
    (χ:XY→ℂ) (hc:Measurable χ) (hI:Integrable χ V) :
    (∫t,χ t*cutRational (fun e=>(q:ℂ)*returnPhase γ t e) ∂V)=
      localizedAbelSeries γ q χ apexSpinLabel+
        ∑s:Fin 3,localizedAbelSeries γ q χ (positiveSpinLabel s) := by
  simp only [restricted_apex_series q γ q0 q1 χ hc hI,restricted_positive_series q γ q0 q1 _ χ hc hI]
  unfold cutRational apexLocalizedKernel positiveLocalizedKernel
  simp only [mul_add,mul_sum]
  rw [integral_add (restricted_apex_integrable q γ q0 q1 χ hc hI)
    (integrable_finset_sum _ (fun s _=>restricted_positive_integrable q γ q0 q1 s χ hc hI))]
  rw [integral_finset_sum _ (fun s _=>restricted_positive_integrable q γ q0 q1 s χ hc hI)]

/-- Finite localized Abel limit of the entire supported rational
integral under explicit phase-interference coefficient hypotheses. -/
theorem localized_gauss_cut_limit (γ : ℝ) (χ:XY→ℂ) (hc:Measurable χ) (hI:Integrable χ V)
    (C0 : ℝ) (Cn0 : 0≤C0) (H0 : LocalFourierDecay γ χ apexSpinLabel C0)
    (C : Fin 3→ℝ) (Cn : ∀s,0≤C s)
    (H : ∀s,LocalFourierDecay γ χ (positiveSpinLabel s) (C s)) :
    Tendsto (fun q=>∫t,χ t*cutRational (fun e=>(q:ℂ)*returnPhase γ t e) ∂V)
      (𝓝[Set.Iio 1] 1)
      (𝓝 ((∑'m:Fin 4→ℕ,localizedWeightedMode γ χ (apexSpinLabel m))+
        ∑s:Fin 3,∑'m:Fin 6→ℕ,localizedWeightedMode γ χ (positiveSpinLabel s m))) := by
  have A:=local_apex_limit γ χ C0 Cn0 H0
  have B:=tendsto_finsetSum univ (fun s _=>local_positive_sector_limit s γ χ (C s) (Cn s) (H s))
  have T:=A.add B
  apply T.congr'
  have h0:∀ᶠq in 𝓝[Set.Iio 1] (1:ℝ),0≤q :=
    (eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h=>h.le
  filter_upwards [h0,self_mem_nhdsWithin] with q q0 q1
  exact (restricted_cut_series q γ q0 q1 χ hc hI).symm

#print axioms restricted_mode_exchange
#print axioms restricted_cut_series
#print axioms localized_gauss_cut_limit
end
end LQG.SpinFoam.Melon
