import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Infinite-mode analytic assembly for the original normalized massive MS
common signed quadratic form. These are the actual norm/series/closed-domain
steps of its companion proof, with the checked source-domain map bounds as
hypotheses. No semibounded form representation theorem is invoked. -/

namespace LQG.Phenomenology.HybridMSCommonFormAnalyticRepair
open scoped BigOperators Topology InnerProductSpace ENNReal
open Filter Set

section Orthogonal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Source-space orthogonal update (new vacuum and pair column) gives an actual
uniform squared graph-norm bound from the summable update costs. -/
theorem update_graph_norm_bound (F : ℕ → H) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (hstep : ∀ n, ‖F (n+1)‖ ^ 2 ≤ (1+a n) * ‖F n‖ ^ 2) :
    ∀ n, ‖F n‖ ^ 2 ≤ Real.exp (∑' i, a i) * ‖F 0‖ ^ 2 := by
  have hf : ∀ n, ‖F n‖ ^ 2 ≤ Real.exp (∑ i ∈ Finset.range n, a i) * ‖F 0‖ ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        ‖F (n+1)‖ ^ 2 ≤ (1+a n) * ‖F n‖ ^ 2 := hstep n
        _ ≤ Real.exp (a n) * (Real.exp (∑ i ∈ Finset.range n, a i) * ‖F 0‖ ^ 2) := by
          exact mul_le_mul (by simpa [add_comm] using Real.add_one_le_exp (a n))
            ih (sq_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (∑ i ∈ Finset.range (n+1), a i) * ‖F 0‖ ^ 2 := by
          rw [Finset.sum_range_succ, Real.exp_add]
          ring
  intro n
  exact (hf n).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hs.sum_le_tsum (Finset.range n) (fun i _ => ha i))) (sq_nonneg _))

/-- Real inner-product proof of the exact squared distance identity for
successive disjoint highest-occupied-mode columns. A complex source Hilbert
space uses its canonical real restriction. -/
theorem orthogonal_column_distance (F : ℕ → H)
    (horth : ∀ m n, m ≤ n → ⟪F m, F n - F m⟫_ℝ = 0) :
    ∀ m n, m ≤ n → dist (F n) (F m) ^ 2 = ‖F n‖ ^ 2 - ‖F m‖ ^ 2 := by
  intro m n hmn
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (F m) (F n - F m) (horth m n hmn)
  rw [show F m + (F n - F m) = F n by abel] at h
  rw [dist_eq_norm]
  linarith

/-- The graph norm does not need an absolutely summable *first* power of the
pair columns. The exact squared orthogonality and summable update costs
produce an actual strong limit in the completed source graph. -/
theorem orthogonal_pair_recursion_limit (F : ℕ → H) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (hstep : ∀ n, ‖F (n+1)‖ ^ 2 ≤ (1+a n) * ‖F n‖ ^ 2)
    (horth : ∀ m n, m ≤ n → ⟪F m, F n - F m⟫_ℝ = 0) :
    ∃ f : H, Tendsto F atTop (𝓝 f) ∧
      ‖f‖ ^ 2 ≤ Real.exp (∑' i, a i) * ‖F 0‖ ^ 2 := by
  let e : ℕ → ℝ := fun n => ‖F n‖ ^ 2
  let M := Real.exp (∑' i, a i) * ‖F 0‖ ^ 2
  have hb : ∀ n, e n ≤ M := update_graph_norm_bound F a ha hs hstep
  have hd := orthogonal_column_distance F horth
  have hmono : Monotone e := by
    intro m n hmn
    have h := hd m n hmn
    dsimp [e]
    nlinarith [sq_nonneg (dist (F n) (F m))]
  have he : Tendsto e atTop (𝓝 (⨆ n, e n)) :=
    tendsto_atTop_ciSup hmono ⟨M, by rintro _ ⟨n,rfl⟩; exact hb n⟩
  have hc : CauchySeq F := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp he (ε^2/3) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn
    have Hn := hN n hn
    have HN := hN N le_rfl
    rw [Real.dist_eq] at Hn HN
    have Hn' := abs_lt.mp Hn
    have HN' := abs_lt.mp HN
    have hdist : dist (F n) (F N) ^ 2 = e n-e N := hd N n hn
    have hsq : dist (F n) (F N) ^ 2 < ε ^ 2 := by linarith
    have hnn : 0 ≤ dist (F n) (F N) := dist_nonneg
    nlinarith
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨f,hf, ?_⟩
  exact le_of_tendsto (hf.norm.pow 2) (Eventually.of_forall hb)

end Orthogonal

section Leakage

/-- Actual triangular (new row plus *all earlier rows*) accumulation. The
row is the squared norm times its physical frequency. Monotonicity of row
energies is not needed for this estimate, only nonnegativity and the
controlled original noncommuting source-map leakage. -/
theorem finite_row_energy_bound (R : ℕ → ℕ → ℝ) (L : ℕ → ℕ → ℝ)
    (b c : ℕ → ℝ)
    (hnew : ∀ k, R k (k+1) ≤ b k)
    (hold : ∀ i k, i < k → R i (k+1) ≤ R i k + L i k)
    (hleak : ∀ k, ∑ i ∈ Finset.range k, L i k ≤ c k) :
    ∀ n, ∑ i ∈ Finset.range n, R i n ≤ ∑ i ∈ Finset.range n, (b i+c i) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h : ∑ i ∈ Finset.range k, R i (k+1) ≤
        ∑ i ∈ Finset.range k, (R i k + L i k) :=
      Finset.sum_le_sum (fun i hi => hold i k (Finset.mem_range.mp hi))
    rw [Finset.sum_add_distrib] at h
    linarith [hnew k, hleak k]

/-- Strong graph row convergence yields the entire infinite renormalized
positive square series, with a bound by the two genuinely summable leakage
series. No term from an earlier mode is discarded. -/
theorem all_mode_square_summable (R L : ℕ → ℕ → ℝ)
    (b c q : ℕ → ℝ)
    (hR : ∀ i k, 0 ≤ R i k) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k)
    (hsb : Summable b) (hsc : Summable c)
    (hnew : ∀ k, R k (k+1) ≤ b k)
    (hold : ∀ i k, i < k → R i (k+1) ≤ R i k + L i k)
    (hleak : ∀ k, ∑ i ∈ Finset.range k, L i k ≤ c k)
    (hlim : ∀ i, Tendsto (R i) atTop (𝓝 (q i))) :
    Summable q ∧ (∑' i, q i) ≤ ∑' i, (b i+c i) := by
  have hq : ∀ i, 0 ≤ q i := fun i => ge_of_tendsto (hlim i) (Eventually.of_forall (hR i))
  have hs : Summable (fun i => b i + c i) := hsb.add hsc
  have hsum : ∀ n, (∑ i ∈ Finset.range n, q i) ≤ ∑' i, (b i+c i) := by
    intro n
    have hfin : Tendsto (fun k => ∑ i ∈ Finset.range n, R i k) atTop
        (𝓝 (∑ i ∈ Finset.range n, q i)) := by
      exact tendsto_finsetSum _ (fun i _ => hlim i)
    apply le_of_tendsto hfin
    filter_upwards [eventually_ge_atTop n] with k hk
    calc
      (∑ i ∈ Finset.range n, R i k) ≤ ∑ i ∈ Finset.range k, R i k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun i _ _ => hR i k)
      _ ≤ ∑ i ∈ Finset.range k, (b i+c i) := finite_row_energy_bound R L b c hnew hold hleak k
      _ ≤ ∑' i, (b i+c i) := hs.sum_le_tsum _ (fun i _ => add_nonneg (hb i) (hc i))
  exact ⟨summable_of_sum_range_le hq hsum, Real.tsum_le_of_sum_range_le hq hsum⟩

end Leakage

section Graph
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Weighted rows are encoded as coordinates of a genuine square-summable
Hilbert-family space, not the topology of mere coordinatewise convergence.
Index none reads the physical vector; some i reads its ith weighted graph
output. Thus a chain such as A N_i^(1/2) is represented by two closed graph
conditions, without assuming the unbounded product itself is closed. -/
def readGraphRow (i : Option ℕ) (p : H × lp (fun _ : ℕ => H) 2) : H :=
  match i with
  | none => p.1
  | some n => p.2 n

theorem continuous_readGraphRow (i : Option ℕ) :
    Continuous (readGraphRow (H := H) i) := by
  cases i with
  | none => exact continuous_fst
  | some n =>
    exact (lp.evalCLM ℝ (fun _ : ℕ => H) 2 n).continuous.comp continuous_snd

/-- A complete comparison graph of chained closed operator rows, with
additional continuous row constraints (such as the oscillator square
linear combination). The norm topology is that of the physical vector and
the whole l² output, so it supplies the closed-domain overlay used in Z. -/
theorem comparison_graph_isComplete
    (a b : ℕ → Option ℕ) (C : ℕ → Set (H × H))
    (hC : ∀ i, IsClosed (C i))
    (extra : Set (H × lp (fun _ : ℕ => H) 2)) (he : IsClosed extra) :
    IsComplete (extra ∩ ⋂ i : ℕ,
      (fun p : H × lp (fun _ : ℕ => H) 2 => (readGraphRow (a i) p, readGraphRow (b i) p)) ⁻¹' C i) := by
  apply IsClosed.isComplete
  apply he.inter
  apply isClosed_iInter
  intro i
  exact (hC i).preimage ((continuous_readGraphRow (a i)).prodMk (continuous_readGraphRow (b i)))

/-- Physical graph limits in any closed original operator row. -/
theorem closed_row_limit {C : Set (H × H)} (hC : IsClosed C)
    (f g : ℕ → H) (x y : H)
    (hfg : ∀ n, (f n,g n) ∈ C)
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    (x,y) ∈ C :=
  hC.mem_of_tendsto (hf.prodMk_nhds hg) (Eventually.of_forall hfg)
end Graph

section Pairing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual full signed weak form on the comparison graph has absolutely
convergent polarized square/number pairings. All weights can be included
in the two row vectors. -/
theorem polarized_row_pairing_summable (x y : ℕ → H)
    (hx : Summable (fun i => ‖x i‖ ^ 2))
    (hy : Summable (fun i => ‖y i‖ ^ 2)) :
    Summable (fun i => |⟪x i, y i⟫_ℝ|) := by
  have hs : Summable (fun i => (‖x i‖ ^ 2 + ‖y i‖ ^ 2) / 2) :=
    (hx.add hy).div_const 2
  refine hs.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
  intro i
  have h := abs_real_inner_le_norm (x i) (y i)
  nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]
end Pairing

#print axioms update_graph_norm_bound
#print axioms orthogonal_column_distance
#print axioms orthogonal_pair_recursion_limit
#print axioms finite_row_energy_bound
#print axioms all_mode_square_summable
#print axioms comparison_graph_isComplete
#print axioms closed_row_limit
#print axioms polarized_row_pairing_summable
end LQG.Phenomenology.HybridMSCommonFormAnalyticRepair
