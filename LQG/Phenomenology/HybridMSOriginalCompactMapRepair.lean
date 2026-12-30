import LQG.Phenomenology.HybridMSOriginalEnergyRepair
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Actual compact inverse source operator of the normalized massive MS
geometry in the exact edge-energy representation. The positive volume
lattice uses a ghost zero coordinate which is killed; on the physical
subspace f_0=0 the map is injective. -/
namespace LQG.Phenomenology.HybridMSOriginalCompactMapRepair
open HybridMSOriginalEnergyRepair
open HybridMSOriginalNeutralRepair (Y Y_bounds)
open scoped BigOperators ENNReal Topology
open Filter
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 500000

lemma geo_sq (f : Geo) : (∑' n, ‖f n‖^2)=‖f‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) f).symm
lemma geo_summable (f : Geo) : Summable (fun n => ‖f n‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable (by norm_num)

noncomputable def tailBound (c D : ℝ) (N : ℕ) : ℝ :=
  5*c*(12/D)^2*((N:ℝ)+1)^(-2/3:ℝ)
lemma tailBound_nonneg (c D : ℝ) (N : ℕ) (hc : 0≤c) :
    0≤tailBound c D N := by unfold tailBound; positivity

noncomputable def edgeVector (c D : ℝ) (N : ℕ) (hc : 0≤c) (hD : 0<D)
    (f : Geo) : Geo :=
  ⟨fun n => grad c (scaledTail D N f) n,
   memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
     (actual_compact_inverse_source_tail c D N f hc hD (geo_summable f)).1)⟩

lemma scaled_add (D : ℝ) (N : ℕ) (f g : Geo) (n : ℕ) :
    scaledTail D N (f+g) n = scaledTail D N f n+scaledTail D N g n := by
  by_cases h : n≤N
  · simp [scaledTail,h]
  · simpa [scaledTail,h,smul_add] using
      (show ((f+g):Geo) n=f n+g n by rfl)
lemma scaled_smul (D : ℝ) (N : ℕ) (a : ℂ) (f : Geo) (n : ℕ) :
    scaledTail D N (a • f) n = a • scaledTail D N f n := by
  by_cases h : n≤N
  · simp [scaledTail,h]
  · simp only [scaledTail,if_neg h]
    rw [Pi.smul_apply,smul_comm]

noncomputable def edgeLinear (c D : ℝ) (N : ℕ) (hc : 0≤c) (hD : 0<D) :
    Geo →ₗ[ℂ] Geo where
  toFun := edgeVector c D N hc hD
  map_add' f g := by
    apply lp.ext
    funext n
    change grad c (scaledTail D N (f+g)) n =
      grad c (scaledTail D N f) n+grad c (scaledTail D N g) n
    simp only [grad,chi,scaled_add]; ring
  map_smul' a f := by
    apply lp.ext
    funext n
    change grad c (scaledTail D N (a • f)) n = a • grad c (scaledTail D N f) n
    simp only [grad,chi,scaled_smul,smul_eq_mul]; ring

lemma edgeVector_norm (c D : ℝ) (N : ℕ) (hc : 0≤c) (hD : 0<D) (f : Geo) :
    ‖edgeVector c D N hc hD f‖≤Real.sqrt (tailBound c D N)*‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [← geo_sq (edgeVector c D N hc hD f),mul_pow,
    Real.sq_sqrt (tailBound_nonneg c D N hc),← geo_sq f]
  exact (actual_compact_inverse_source_tail c D N f hc hD (geo_summable f)).2

noncomputable def edgeSource (c D : ℝ) (N : ℕ) (hc : 0≤c) (hD : 0<D) :
    Geo →L[ℂ] Geo :=
  (edgeLinear c D N hc hD).mkContinuous (Real.sqrt (tailBound c D N))
    (edgeVector_norm c D N hc hD)

/-- Actual original edge-coordinate representation of K* on the entire
positive physical semilattice. Its tail norm is controlled by the
published regularized inverse volume, uniformly in all input states. -/
theorem original_source_operator_tail (c D : ℝ) (N : ℕ) (hc : 0≤c) (hD : 0<D) :
    ‖edgeSource c D N hc hD‖ ≤ Real.sqrt (tailBound c D N) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (edgeVector_norm c D N hc hD)

noncomputable def approximant (c D : ℝ) (N : ℕ) (hc : 0≤c) (hD : 0<D) : Geo →L[ℂ] Geo :=
  edgeSource c D 0 hc hD-edgeSource c D N hc hD

/-- Exact finite-support output of the difference between full K* and
the genuine tail, including the last boundary edge. -/
theorem approximant_support (c D : ℝ) (N : ℕ) (hc : 0≤c) (hD : 0<D)
    (f : Geo) (n : ℕ) (hn : N<n) : approximant c D N hc hD f n=0 := by
  change grad c (scaledTail D 0 f) n-grad c (scaledTail D N f) n=0
  simp [grad,chi,scaledTail,show ¬n≤0 by omega, show ¬n+1≤0 by omega,
    not_le.mpr hn,show ¬n+1≤N by omega]

noncomputable def rowProjection (T : Geo →L[ℂ] Geo) (n : ℕ) : Geo →L[ℂ] Geo :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 n).comp
    ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).comp T)
theorem rowProjection_compact (T : Geo →L[ℂ] Geo) (n : ℕ) :
    IsCompactOperator (rowProjection T n) := by
  have h : IsCompactOperator ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).comp T) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  exact h.clm_comp (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 n)

/-- The true finite-volume source approximation is an actual finite
sum of rank-one compact edge-coordinate operators. -/
theorem approximant_finite_sum (c D : ℝ) (N : ℕ) (hc : 0≤c) (hD : 0<D) :
    approximant c D N hc hD =
      ∑ n ∈ Finset.range (N+1), rowProjection (approximant c D N hc hD) n := by
  ext f k
  have hpoint : ∀ s : Finset ℕ,
      ((∑ n ∈ s, rowProjection (approximant c D N hc hD) n) f) k =
        ∑ n ∈ s, (rowProjection (approximant c D N hc hD) n f) k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha,FunLike.coe_add,Pi.add_apply,ih]
  rw [hpoint]
  have hh : ∀ n, rowProjection (approximant c D N hc hD) n f k =
      if k=n then approximant c D N hc hD f n else 0 := by
    intro n
    change lp.single (E:=fun _ : ℕ => ℂ) (2:ℝ≥0∞) n (approximant c D N hc hD f n) k = _
    by_cases hn : k=n
    · subst k
      simp [lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hn,if_neg hn]
  simp_rw [hh]
  by_cases hk : k≤N
  · rw [Finset.sum_eq_single k
      (fun i _ hi => by simp [Ne.symm hi])
      (fun h => False.elim (h (Finset.mem_range.mpr (by omega)))),if_pos rfl]
  · rw [approximant_support c D N hc hD f k (Nat.lt_of_not_ge hk)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hki : k≠i := by
      have hil := Finset.mem_range.mp hi
      omega
    simp [hki]

lemma compact_sum (s : Finset ℕ) (T : Geo →L[ℂ] Geo) :
    IsCompactOperator ((∑ n ∈ s, rowProjection T n : Geo →L[ℂ] Geo) : Geo → Geo) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : Geo → Geo))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (rowProjection_compact T a).add ih

/-- Actual norm convergence of the original finite-rank source
approximants; this proves compactness, without taking compactness as a
hypothesis in the inverse congruence. -/
theorem original_source_is_compact (c D : ℝ) (hc : 0≤c) (hD : 0<D) :
    IsCompactOperator (edgeSource c D 0 hc hD) := by
  have ht : Tendsto (fun N : ℕ => Real.sqrt (tailBound c D N)) atTop (𝓝 0) := by
    have hN : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hr : Tendsto (fun N : ℕ => ((N:ℝ)+1)^(-2/3:ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,show -(2/3:ℝ)=(-2/3:ℝ) by ring] using
        (tendsto_rpow_neg_atTop (by norm_num : 0<(2/3:ℝ))).comp hN
    have h := hr.const_mul (5*c*(12/D)^2)
    have hz : Tendsto (fun N : ℕ => tailBound c D N) atTop (𝓝 0) := by
      simpa only [tailBound,mul_zero] using h
    have hs := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp hz
    simpa only [Function.comp_def,Real.sqrt_zero] using hs
  have hlim : Tendsto (fun N : ℕ => approximant c D N hc hD) atTop (𝓝 (edgeSource c D 0 hc hD)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro N
    have he : approximant c D N hc hD-edgeSource c D 0 hc hD =
        -(edgeSource c D N hc hD) := by unfold approximant; abel
    rw [he,norm_neg]
    exact original_source_operator_tail c D N hc hD
  apply isCompactOperator_of_tendsto hlim
  filter_upwards with N
  rw [approximant_finite_sum c D N hc hD]
  exact compact_sum (Finset.range (N+1)) _

/-- The actual full gradient has no kernel on the physical positive
semilattice; the only additional coordinate in this Nat encoding is
the absent n=0 boundary. -/
theorem original_source_kernel (c D : ℝ) (hc : 0<c) (hD : 0<D)
    (f : Geo) (hzero : f 0=0) (h : edgeSource c D 0 hc.le hD f=0) :
    f=0 := by
  have hg : ∀ n : ℕ, grad c (scaledTail D 0 f) n=0 := by
    intro n
    exact congrArg (fun v : Geo => v n) h
  have hstep : ∀ n : ℕ, chi (scaledTail D 0 f) (n+1)=chi (scaledTail D 0 f) n := by
    intro n
    have hs : 0<Real.sqrt (c*((n:ℝ)+1/2)) := Real.sqrt_pos.2 (by positivity)
    have hx := hg n
    unfold grad at hx
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp hx).resolve_left (by exact_mod_cast hs.ne')
  have hz : ∀ n : ℕ, chi (scaledTail D 0 f) n=0 := by
    intro n
    induction n with
    | zero => simp [chi,scaledTail]
    | succ n ih => exact (hstep n).trans ih
  apply lp.ext
  funext n
  by_cases hn : n=0
  · subst n; exact hzero
  have hn0 : 0<n := Nat.pos_of_ne_zero hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hn0)
  have hY : 0<Y D n := (by positivity : 0<(D/12)*(n:ℝ)^(4/3:ℝ)).trans_le (Y_bounds D n hD hn0).1
  have hx := hz n
  simp only [chi,scaledTail,show ¬n≤0 by omega,if_neg,Complex.real_smul] at hx
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by exact_mod_cast hs.ne'))).resolve_left
    (by exact_mod_cast inv_ne_zero hY.ne')

#print axioms original_source_operator_tail
#print axioms approximant_finite_sum
#print axioms original_source_is_compact
#print axioms original_source_kernel
end LQG.Phenomenology.HybridMSOriginalCompactMapRepair
