import LQG.SpinFoam.RepairGreenAllRanks

/- A resolvent proof. There are no K-neighbour matrices, generator
   derivatives, trace recursions, or limiting magnetic-column truncations.
   See DIRECT.md for the H³ pushforward identity used below. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- The normalized radial resolvent is a probability average. The state
space consists of unit vectors, p is their minimal-type probability,
and F is the screened Green expectation. The two form bounds are
diagonal blocks and the mixed term vanishes by compact invariance. -/
theorem screened_maximum {U : Type*} [MeasurableSpace U] [Nonempty U]
    (F p : U → ℝ) (C δ : ℝ) (hd : 0 < δ) (hc : 0 ≤ C)
    (bounded : BddAbove (range F))
    (proj : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (split : ∀ v, ∃ w, F v ≤ C * p v + F w * (1 - p v))
    (walk : ∀ d : ℝ, 0 < d → ∀ v, ∃ μ : Measure U,
      IsProbabilityMeasure μ ∧ Integrable (fun w => p w + d * F w) μ ∧
      (d + δ) * F v = ∫ w, (p w + d * F w) ∂μ) :
    ∀ v, F v ≤ C := by
  let M := sSup (range F)
  have upper (w : U) : F w ≤ M := le_csSup bounded (mem_range_self w)
  suffices hm : M ≤ C from fun v => (upper v).trans hm
  by_contra! h
  let d := 1 / (M - C)
  have hd' : 0 < d := one_div_pos.mpr (sub_pos.mpr h)
  have eq : d * (M - C) = 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
  have step (w : U) : p w + d * F w ≤ d * M := by
    obtain ⟨u, hu⟩ := split w
    have h1 := hu.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (upper u) (sub_nonneg.mpr (proj w).2)))
    calc
      _ ≤ p w + d * (C * p w + M * (1 - p w)) := by gcongr
      _ = d * M := by linear_combination -p w * eq
  have hp : 0 < d + δ := add_pos hd' hd
  have sub : M ≤ d * M / (d + δ) := by
    apply csSup_le (range_nonempty F)
    rintro _ ⟨v,rfl⟩
    obtain ⟨μ,hi,hiF,e⟩ := walk d hd' v
    letI : IsProbabilityMeasure μ := hi
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm, e]
    simpa using (integral_mono hiF (integrable_const (μ:=μ) (d*M)) step)
  have lt := mul_pos hd (lt_of_le_of_lt hc h)
  nlinarith [(le_div_iff₀ hp).mp sub]

/-- Pass to the unscreened kernel through increasing cutoffs of the
screening length, for each test vector separately. -/
theorem full_green_from_resolvents {U : Type*} [MeasurableSpace U] [Nonempty U]
    (γ : ℝ) (n : ℕ) (p G : U → ℝ) (F : ℕ → U → ℝ) (δ : ℕ → ℝ)
    (hd : ∀ k, 0 < δ k)
    (bounded : ∀ k, BddAbove (range (F k)))
    (proj : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (split : ∀ k v, ∃ w, F k v ≤ greenMinimalScalar γ n * p v + F k w * (1-p v))
    (walk : ∀ k, ∀ d : ℝ, 0 < d → ∀ v, ∃ μ : Measure U,
      IsProbabilityMeasure μ ∧ Integrable (fun w => p w + d * F k w) μ ∧
      (d + δ k) * F k v = ∫ w, (p w + d * F k w) ∂μ)
    (limit : ∀ v, Tendsto (fun k => F k v) atTop (𝓝 (G v))) :
    ∀ v, G v ≤ (33+16*Real.log ((n:ℝ)+1))/((n:ℝ)+1) := by
  let C := (33+16*Real.log ((n:ℝ)+1))/((n:ℝ)+1)
  have hc : 0 ≤ C := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ n+1 by simp)
    unfold C
    positivity
  intro v
  apply le_of_tendsto (limit v)
  filter_upwards with k
  apply screened_maximum (F k) p C (δ k) (hd k) hc (bounded k) proj _ (walk k) v
  intro x
  obtain ⟨w,hw⟩ := split k x
  exact ⟨w,hw.trans (add_le_add
    (mul_le_mul_of_nonneg_right (green_minimal_bound γ n) (proj x).1) le_rfl)⟩

end
end LQG.SpinFoam.Magnetic


#print axioms LQG.SpinFoam.Magnetic.screened_maximum
#print axioms LQG.SpinFoam.Magnetic.full_green_from_resolvents
