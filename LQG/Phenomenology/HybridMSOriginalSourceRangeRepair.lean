import LQG.Phenomenology.HybridMSOriginalCompactMapRepair
import LQG.Phenomenology.HybridMSOriginalGradientDensityRepair

/-! The compact original inverse source operator has dense range in the
actual gradient-energy representation. Every finite target is approached
by true physical finite-source preimages, not merely arbitrary gradients. -/
namespace LQG.Phenomenology.HybridMSOriginalSourceRangeRepair
open HybridMSOriginalEnergyRepair (Geo grad chi scaledTail)
open HybridMSOriginalCompactMapRepair (edgeSource geo_sq)
open HybridMSOriginalNeutralRepair (Y Y_bounds)
open HybridMSOriginalGradientDensityRepair (weight weight_pos actual_weighted_gradient_density)
open scoped BigOperators ENNReal Topology
open Filter Set
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

lemma source_finite_targets (c D : ℝ) (hc : 0<c) (hD : 0<D) (v : Geo) (N : ℕ)
    (hv : ∀ n, N≤n → v n=0) :
    v ∈ closure (Set.range (edgeSource c D 0 hc.le hD)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let g : ℕ→ℂ := fun n => (Real.sqrt (c*weight n))⁻¹ • v n
  have hg : ∀ n, N≤n → g n=0 := by
    intro n hn; simp [g,hv n hn]
  obtain ⟨f,⟨M,hf⟩,herr⟩ := actual_weighted_gradient_density c g N hc hg (ε^2) (by positivity)
  let x : Geo := ⟨fun n => Y D n • f n,memℓp_gen (by
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    apply summable_of_ne_finset_zero (s := Finset.range M)
    intro n hn
    have hmn : M≤n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
    simp [hf n hmn])⟩
  have hx : ∀ n, x n=Y D n • f n := fun _ => rfl
  have hy : ∀ n, chi (scaledTail D 0 x) n = (Real.sqrt (n:ℝ):ℝ) • f n := by
    intro n
    by_cases hn : n=0
    · simp [hn,chi]
    · have hn0 := Nat.pos_of_ne_zero hn
      have hY : 0<Y D n :=
        (by positivity : 0<(D/12)*(n:ℝ)^(4/3:ℝ)).trans_le (Y_bounds D n hD hn0).1
      rw [chi,← Complex.real_smul,scaledTail,if_neg (by omega : ¬n≤0),hx]
      rw [show (Y D n)⁻¹ • (Y D n • f n)=f n by
        rw [smul_smul,inv_mul_cancel₀ hY.ne',one_smul]]
  have hvg : ∀ n, Real.sqrt (c*weight n) • g n = v n := by
    intro n
    have hp : 0<Real.sqrt (c*weight n) := Real.sqrt_pos.2 (mul_pos hc (weight_pos n))
    change Real.sqrt (c*weight n) • ((Real.sqrt (c*weight n))⁻¹ • v n)=v n
    rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hrow : ∀ n, grad c (scaledTail D 0 x) n-v n =
      Real.sqrt (c*weight n) •
        (Real.sqrt ((n+1:ℕ):ℝ) • f (n+1)-Real.sqrt (n:ℝ) • f n-g n) := by
    intro n
    rw [grad,← Complex.real_smul,hy,hy,← hvg n]
    unfold weight
    simp only [smul_sub]
  have hnorm : ‖edgeSource c D 0 hc.le hD x-v‖^2 =
      ∑' n : ℕ, c*weight n*
        ‖Real.sqrt ((n+1:ℕ):ℝ) • f (n+1)-Real.sqrt (n:ℝ) • f n-g n‖^2 := by
    rw [← geo_sq]
    apply tsum_congr
    intro n
    change ‖grad c (scaledTail D 0 x) n-v n‖^2=_
    rw [hrow,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt (mul_nonneg hc.le (weight_pos n).le)]
  have hb : ‖edgeSource c D 0 hc.le hD x-v‖ < ε :=
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hnorm.trans_lt herr)
  refine ⟨edgeSource c D 0 hc.le hD x,⟨x,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact hb

/-- True dense range of the full compact source map, by finite-energy
gradient correction plus the actual canonical finite ℓ² projection. -/
theorem original_source_dense_range (c D : ℝ) (hc : 0<c) (hD : 0<D) :
    DenseRange (edgeSource c D 0 hc.le hD) := by
  intro v
  let T := edgeSource c D 0 hc.le hD
  have hsum := lp.hasSum_single (p := (2:ℝ≥0∞)) (by norm_num) v
  apply isClosed_closure.mem_of_tendsto hsum
  filter_upwards with s
  let u : Geo := ∑ n ∈ s,lp.single (E:=fun _ : ℕ => ℂ) (2:ℝ≥0∞) n (v n)
  obtain ⟨N,hN⟩ := s.bddAbove
  have hu : ∀ k, N+1≤k → u k=0 := by
    intro k hk
    dsimp [u]
    have he : ∀ t : Finset ℕ,
        (∑ n ∈ t,lp.single (E:=fun _ : ℕ => ℂ) (2:ℝ≥0∞) n (v n)) k =
          ∑ n ∈ t,lp.single (E:=fun _ : ℕ => ℂ) (2:ℝ≥0∞) n (v n) k := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp only [Finset.sum_insert ha,lp.coeFn_add,Pi.add_apply,ih]
    rw [he]
    apply Finset.sum_eq_zero
    intro n hn
    have hle : n≤N := hN hn
    exact lp.single_apply_ne _ _ _ (by omega)
  exact source_finite_targets c D hc hD u (N+1) hu

#print axioms source_finite_targets
#print axioms original_source_dense_range
end LQG.Phenomenology.HybridMSOriginalSourceRangeRepair
