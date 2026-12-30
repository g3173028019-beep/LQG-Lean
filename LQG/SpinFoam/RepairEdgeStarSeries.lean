import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Formal repair of the ordinary 4→2 edge-star convergence argument (manuscript 77).
The finite normal/tag contraction is externally supplied by its actual analytic
local vertex theorem: each of four normalized vertex tensors has the stated
d^{-3/2} bound, and contraction over matched normalized tags costs at most their
product. These are local analytic inputs; the spin series, shell counting and
norm tail are proved here, not hypotheses. n is the minimum doubled spin.
-/
namespace LQG.SpinFoam.RepairEdgeStarSeries
open Finset Filter
open scoped Topology
noncomputable section

abbrev Offsets (w : ℕ) := Fin 4 → Fin (w+1)
def colors {w : ℕ} (n : ℕ) (o : Offsets w) : Fin 4 → ℕ :=
  fun i => n + (o i).val
def minZero {w : ℕ} (o : Offsets w) : Prop := ∃ i, (o i).val = 0

/-- Distinct physical minimum/offset histories do not duplicate a colour tuple. -/
theorem colors_injective {w n m : ℕ} {o p : Offsets w}
    (ho : minZero o) (hp : minZero p)
    (h : colors n o = colors m p) : n=m ∧ o=p := by
  obtain ⟨i, hi⟩ := ho
  obtain ⟨j, hj⟩ := hp
  have hi' := congrFun h i
  have hj' := congrFun h j
  simp only [colors, hi, hj, Nat.add_zero] at hi' hj'
  have e : n=m := by omega
  refine ⟨e, ?_⟩
  subst m
  funext k
  apply Fin.ext
  have hk := congrFun h k
  simp only [colors] at hk
  omega

/-- Every constrained physical colour tuple has its unique minimum and bounded offsets.
The polygon estimate gives pairwise differences bounded by w on the tetrahedral link. -/
theorem colors_cover {w : ℕ} (x : Fin 4 → ℕ)
    (h : ∀ i j, x i ≤ x j+w) :
    ∃ (n : ℕ) (o : Offsets w), minZero o ∧ colors n o=x := by
  classical
  let s := Finset.univ.image x
  have hs : s.Nonempty := ⟨x 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  let n := s.min' hs
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  have low (i : Fin 4) : n ≤ x i := Finset.min'_le s _ (Finset.mem_image.mpr ⟨i, by simp, rfl⟩)
  let o : Offsets w := fun i => ⟨x i-n, by
    have hh := h i j
    change x j = n at hj
    omega⟩
  refine ⟨n, o, ⟨j, ?_⟩, ?_⟩
  · change x j - n = 0
    change x j = n at hj
    omega
  · funext i
    change n + (x i-n) = x i
    exact Nat.add_sub_of_le (low i)

def dim {w : ℕ} (n : ℕ) (o : Offsets w) (i : Fin 4) : ℝ :=
  (colors n o i : ℝ)+1
def weight {w : ℕ} (n : ℕ) (o : Offsets w) : ℝ := ∏ i : Fin 4, dim n o i

lemma dim_bound {w : ℕ} (n : ℕ) (o : Offsets w) (i : Fin 4) :
    0 ≤ dim n o i ∧ dim n o i ≤ ((w:ℝ)+1)*((n:ℝ)+1) := by
  have h : (o i).val ≤ w := Nat.le_of_lt_succ (o i).isLt
  have h' : ((o i).val:ℝ) ≤ w := by exact_mod_cast h
  unfold dim colors
  push_cast
  constructor
  · positivity
  · nlinarith [mul_nonneg (Nat.cast_nonneg w : (0:ℝ)≤w) (Nat.cast_nonneg n : (0:ℝ)≤n)]

lemma weight_bound {w : ℕ} (n : ℕ) (o : Offsets w) :
    0 ≤ weight n o ∧ weight n o ≤ ((w:ℝ)+1)^4*((n:ℝ)+1)^4 := by
  unfold weight
  constructor
  · exact Finset.prod_nonneg fun i _ => (dim_bound n o i).1
  · calc
      (∏ i : Fin 4, dim n o i) ≤ ∏ _i : Fin 4, ((w:ℝ)+1)*((n:ℝ)+1) :=
        Finset.prod_le_prod₀ (fun i _ => (dim_bound n o i).1) (fun i _ => (dim_bound n o i).2)
      _ = _ := by simp [mul_pow]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Actual minimum-encoded physical summand with one standard dimension per closed face.
'contract' is the completely integrated normalized tag contraction, not a selected radial term. -/
def amplitudeTerm {w : ℕ} (contract : ℕ → Offsets w → E) (n : ℕ) (o : Offsets w) : E := by
  classical
  exact if minZero o then weight n o • contract n o else 0

/-- The paper's four local n^{-3/2} estimates and normalized tag contraction yield the
actual inverse-square shell coefficient estimate. -/
theorem coefficient_bound {w : ℕ} (contract : ℕ → Offsets w → E)
    (v : ℕ → Offsets w → Fin 4 → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hV : ∀ n o i, 0 ≤ v n o i ∧ v n o i ≤ c / (((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1)))
    (hC : ∀ n o, ‖contract n o‖ ≤ ∏ i : Fin 4, v n o i)
    (n : ℕ) (o : Offsets w) :
    ‖amplitudeTerm contract n o‖ ≤ ((w:ℝ)+1)^4*c^4/((n:ℝ)+1)^2 := by
  classical
  let d : ℝ := (n:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hss : (Real.sqrt d)^2 = d := Real.sq_sqrt hd.le
  have hv : (∏ i : Fin 4, v n o i) ≤ (c/(d*Real.sqrt d))^4 := by
    calc
      (∏ i : Fin 4, v n o i) ≤ ∏ _i : Fin 4, c/(d*Real.sqrt d) :=
        Finset.prod_le_prod₀ (fun i _ => (hV n o i).1) (fun i _ => (hV n o i).2)
      _ = _ := by simp [div_pow]
  have hpow : (c/(d*Real.sqrt d))^4 = c^4/d^6 := by
    rw [div_pow, mul_pow]
    have hsub : (Real.sqrt d)^4 = d^2 := by rw [show (4:ℕ)=2*2 by decide, pow_mul, hss]
    rw [hsub, ← pow_add]
  have ht : ‖contract n o‖ ≤ c^4 / d^6 := (hC n o).trans (hv.trans_eq hpow)
  unfold amplitudeTerm
  split_ifs with h
  · rw [norm_smul, Real.norm_of_nonneg (weight_bound n o).1]
    calc
      weight n o * ‖contract n o‖ ≤ ((w:ℝ)+1)^4*d^4 * (c^4/d^6) :=
        mul_le_mul (weight_bound n o).2 ht (norm_nonneg _) (by positivity)
      _ = _ := by
        change ((w:ℝ)+1)^4*d^4*(c^4/d^6)=((w:ℝ)+1)^4*c^4/d^2
        field_simp
        <;> ring
  · rw [norm_zero]
    positivity

lemma invsq_summable : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
  have h : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  simpa [Nat.cast_add] using (summable_nat_add_iff 1).2 h

/-- Tail of the summable inverse-square majorant via telescoping; valid even N=0. -/
theorem invsq_tail (N : ℕ) :
    ∑' n : ℕ, 1/((↑(n+N) : ℝ)+1)^2 ≤ 2/((N:ℝ)+1) := by
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro k
  have h (i : ℕ) : 1/((↑(i+N) : ℝ)+1)^2 ≤
      2*(1/((↑(i+N) : ℝ)+1)-1/((↑(i+1+N) : ℝ)+1)) := by
    push_cast
    have hh : 0 ≤ (i:ℝ)+(N:ℝ) := by positivity
    have h1 : 0 < (i:ℝ)+(N:ℝ)+1 := by linarith
    have h2 : 0 < (i:ℝ)+1+(N:ℝ)+1 := by linarith
    field_simp [ne_of_gt h1,ne_of_gt h2]
    <;> nlinarith
  calc
    (∑ i ∈ Finset.range k, 1/((↑(i+N) : ℝ)+1)^2) ≤
        ∑ i ∈ Finset.range k, 2*(1/((↑(i+N) : ℝ)+1)-1/((↑(i+1+N) : ℝ)+1)) :=
      Finset.sum_le_sum (fun i _ => h i)
    _ = 2*(1/((N:ℝ)+1)-1/((↑(k+N) : ℝ)+1)) := by
      rw [← Finset.mul_sum]
      rw [show (∑ i ∈ Finset.range k, (1/((↑(i+N) : ℝ)+1)-
        1/((↑(i+1+N) : ℝ)+1))) =
        1/((↑(0+N) : ℝ)+1)-1/((↑(k+N) : ℝ)+1) by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            ring]
      simp
    _ ≤ _ := by
      have hnn : 0 ≤ 1 / ((↑(k+N) : ℝ)+1) := by positivity
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (sub_le_self (1/((N:ℝ)+1)) hnn) (by norm_num : (0:ℝ)≤2)

variable {w : ℕ}

def shell (contract : ℕ → Offsets w → E) (n : ℕ) : E :=
  ∑ o : Offsets w, amplitudeTerm contract n o
def shellAbs (contract : ℕ → Offsets w → E) (n : ℕ) : ℝ :=
  ∑ o : Offsets w, ‖amplitudeTerm contract n o‖

/-- Absolute summability of all independently labelled physical tuples, not only a
formal summation over one common radial spin. -/
theorem absolute_shell_sum (contract : ℕ → Offsets w → E) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ n o, ‖amplitudeTerm contract n o‖ ≤ K/((n:ℝ)+1)^2) :
    Summable (shellAbs contract) := by
  apply Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (fun n => ?_) (invsq_summable.mul_left ((Fintype.card (Offsets w):ℝ)*K))
  calc
    (∑ o : Offsets w, ‖amplitudeTerm contract n o‖) ≤
        ∑ _o : Offsets w, K/((n:ℝ)+1)^2 := Finset.sum_le_sum (fun o _ => h n o)
    _ = _ := by simp [div_eq_mul_inv, mul_assoc]

theorem absolute_tuple_sum (contract : ℕ → Offsets w → E) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ n o, ‖amplitudeTerm contract n o‖ ≤ K/((n:ℝ)+1)^2) :
    Summable (fun q : ℕ × Offsets w => ‖amplitudeTerm contract q.1 q.2‖) := by
  apply (summable_prod_of_nonneg (fun q => norm_nonneg _)).2
  constructor
  · intro n
    exact Summable.of_finite
  · simp_rw [tsum_fintype]
    change Summable (shellAbs contract)
    exact absolute_shell_sum contract K hK h

def fullAmplitude (contract : ℕ → Offsets w → E) : E :=
  ∑' q : ℕ × Offsets w, amplitudeTerm contract q.1 q.2

theorem full_eq_shell (contract : ℕ → Offsets w → E) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ n o, ‖amplitudeTerm contract n o‖ ≤ K/((n:ℝ)+1)^2) :
    fullAmplitude contract = ∑' n, shell contract n := by
  unfold fullAmplitude shell
  rw [(absolute_tuple_sum contract K hK h).of_norm.tsum_prod']
  · simp only [tsum_fintype]
  · exact fun _ => Summable.of_finite

theorem cutoff_converges (contract : ℕ → Offsets w → E) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ n o, ‖amplitudeTerm contract n o‖ ≤ K/((n:ℝ)+1)^2) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, shell contract n) atTop
      (𝓝 (fullAmplitude contract)) := by
  rw [full_eq_shell contract K hK h]
  have hs : Summable (shell contract) :=
    ((absolute_shell_sum contract K hK h).of_norm_bounded (fun n => by
      unfold shell shellAbs
      exact norm_sum_le _ _))
  exact hs.hasSum.tendsto_sum_nat


/- General quantitative norm tail, with actual Hilbert/Banach summation. -/
set_option maxHeartbeats 600000 in
theorem inverse_square_series_tail (f : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, ‖f n‖ ≤ C*(1/((n:ℝ)+1)^2)) (N : ℕ) :
    ‖(∑' n, f n) - ∑ n ∈ Finset.range N, f n‖ ≤ C*(2/((N:ℝ)+1)) := by
  have hsNorm : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound (invsq_summable.mul_left C)
  have hsTail : Summable (fun n => ‖f (n+N)‖) :=
    (summable_nat_add_iff N).2 hsNorm
  have hsInv : Summable (fun n : ℕ => 1/((↑(n+N):ℝ)+1)^2) :=
    (summable_nat_add_iff N).2 invsq_summable
  rw [← hsNorm.of_norm.sum_add_tsum_nat_add N, add_sub_cancel_left]
  calc
    ‖∑' n, f (n+N)‖ ≤ ∑' n, ‖f (n+N)‖ :=
      norm_tsum_le_tsum_norm hsTail
    _ ≤ ∑' n, C*(1/((↑(n+N):ℝ)+1)^2) :=
      hsTail.tsum_le_tsum (fun n => hbound (n+N)) (hsInv.mul_left C)
    _ ≤ C * (2/((N:ℝ)+1)) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (invsq_tail N) hC

/-- Quantitative norm error of the full physical shell exhaustion. -/
theorem cutoff_norm_tail (contract : ℕ → Offsets w → E) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ n o, ‖amplitudeTerm contract n o‖ ≤ K/((n:ℝ)+1)^2)
    (N : ℕ) :
    ‖fullAmplitude contract - ∑ n ∈ Finset.range N, shell contract n‖ ≤
      ((Fintype.card (Offsets w):ℝ)*K)*(2/((N:ℝ)+1)) := by
  rw [full_eq_shell contract K hK h]
  apply inverse_square_series_tail
  · positivity
  · intro n
    unfold shell
    calc
      ‖∑ o : Offsets w, amplitudeTerm contract n o‖ ≤
        ∑ o : Offsets w, ‖amplitudeTerm contract n o‖ := norm_sum_le _ _
      _ ≤ ∑ _o : Offsets w, K/((n:ℝ)+1)^2 := Finset.sum_le_sum (fun o _ => h n o)
      _ = _ := by simp [div_eq_mul_inv, mul_assoc]

/-- The max-spin physical cutoff differs from the minimum-shell cutoff by at most w.
This is an actual finite-width admissibility consequence, not a new spin restriction. -/
theorem max_omission_requires_min {w n L : ℕ} (o : Offsets w)
    (h : ∃ i, L < colors n o i) : L < n+w := by
  obtain ⟨i,hi⟩ := h
  have hd : (o i).val ≤ w := Nat.le_of_lt_succ (o i).isLt
  unfold colors at hi
  omega

#print axioms cutoff_norm_tail
#print axioms max_omission_requires_min
#print axioms coefficient_bound
#print axioms colors_cover
#print axioms colors_injective
#print axioms invsq_tail
#print axioms absolute_tuple_sum
#print axioms full_eq_shell
#print axioms cutoff_converges
end
end LQG.SpinFoam.RepairEdgeStarSeries

