import LQG.Phenomenology.HybridMSOriginalGreenRepair
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Exact original edge-form density proof of the inverse MS threshold
Green kernel: finite gradients with zero total sum are dense because
the actual half-lattice resistance diverges. -/
namespace LQG.Phenomenology.HybridMSOriginalGradientDensityRepair
open HybridMSOriginalGreenRepair (resistance resistance_log_bounds resistance_nonneg)
open scoped BigOperators
open Filter
set_option maxHeartbeats 400000

noncomputable def weight (k : ℕ) : ℝ := (k:ℝ)+1/2
lemma weight_pos (k : ℕ) : 0<weight k := by unfold weight; positivity

noncomputable def remoteResistance (N M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico N M, (weight k)⁻¹

/-- The original remote gradient interval has exactly twice the difference
of odd harmonic partial resistances, not an imposed large coupling. -/
theorem actual_remote_resistance (N M : ℕ) (hNM : N≤M) :
    remoteResistance N M=2*(resistance M-resistance N) := by
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun k : ℕ => 1/(2*(k:ℝ)+1)) hNM
  change resistance N+(∑ k ∈ Finset.Ico N M, 1/(2*(k:ℝ)+1))=resistance M at hsplit
  unfold remoteResistance
  calc
    _ = ∑ k ∈ Finset.Ico N M, 2*(1/(2*(k:ℝ)+1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      unfold weight
      have hp : 0<(k:ℝ)+1/2 := by positivity
      field_simp [hp.ne',show 2*(k:ℝ)+1 ≠ 0 by positivity]
      <;> ring
    _ = _ := by rw [← Finset.mul_sum]; linarith

/-- The actual distant interval resistance is arbitrarily large, even
with its first edge held fixed. -/
theorem actual_remote_resistance_unbounded (N : ℕ) (A : ℝ) :
    ∃ M : ℕ, N<M ∧ A<remoteResistance N M := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (N:ℝ) (Real.exp (A+2*resistance N)))
  have hNM : N<M := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hM)
  have he : Real.exp (A+2*resistance N)<(M:ℝ)+1 :=
    (lt_of_le_of_lt (le_max_right _ _) hM).trans (by linarith)
  have hlog := Real.log_lt_log (Real.exp_pos _) he
  rw [Real.log_exp] at hlog
  refine ⟨M,hNM,?_⟩
  rw [actual_remote_resistance N M hNM.le]
  linarith [(resistance_log_bounds M).1]

noncomputable def total (N : ℕ) (g : ℕ → ℂ) : ℂ := ∑ k ∈ Finset.range N, g k
noncomputable def correction (N M : ℕ) (g : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k ∈ Finset.Ico N M then
    (-(1/(weight k*remoteResistance N M)):ℝ) • total N g
  else 0
noncomputable def corrected (N M : ℕ) (g : ℕ → ℂ) (k : ℕ) : ℂ :=
  g k+correction N M g k

/-- Exact original zero-sum gradient correction. -/
theorem actual_correction_sum (N M : ℕ) (g : ℕ → ℂ)
    (hR : 0<remoteResistance N M) :
    (∑ k ∈ Finset.Ico N M, correction N M g k) = -total N g := by
  have he : ∀ k∈Finset.Ico N M, correction N M g k =
      (-(1/(weight k*remoteResistance N M)):ℝ) • total N g := by
    intro k hk; simp [correction,hk]
  rw [Finset.sum_congr rfl he, ← Finset.sum_smul]
  have hcoeff :
      (∑ k ∈ Finset.Ico N M, -(1/(weight k*remoteResistance N M)):ℝ) = -1 := by
    calc
      _ = ∑ k ∈ Finset.Ico N M, (-(remoteResistance N M)⁻¹)*(weight k)⁻¹ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [one_div,mul_inv_rev]; ring
      _ = _ := by
        rw [← Finset.mul_sum]
        change -(remoteResistance N M)⁻¹*remoteResistance N M= -1
        field_simp [hR.ne']
  rw [hcoeff,neg_one_smul]

theorem actual_corrected_total (N M : ℕ) (g : ℕ → ℂ)
    (hNM : N≤M) (hR : 0<remoteResistance N M)
    (hg : ∀ n, N≤n → g n=0) :
    total M (corrected N M g)=0 := by
  have hs : Finset.Ico N M ⊆ Finset.range M := fun i hi =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hsub : Finset.range N ⊆ Finset.range M := fun i hi =>
    Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hNM)
  have hbase : (∑ i ∈ Finset.range M,g i)=total N g := by
    unfold total
    symm
    apply Finset.sum_subset hsub
    intro i hi hnot
    exact hg i (Nat.le_of_not_gt (fun h => hnot (Finset.mem_range.mpr h)))
  have hcor : (∑ i ∈ Finset.range M,correction N M g i) =
      ∑ i ∈ Finset.Ico N M, correction N M g i := by
    symm
    apply Finset.sum_subset hs
    intro i hi hnot
    simp [correction,hnot]
  unfold total corrected
  rw [Finset.sum_add_distrib,hbase,hcor,actual_correction_sum N M g hR,add_neg_cancel]

lemma actual_corrected_support (N M : ℕ) (g : ℕ → ℂ)
    (hNM : N≤M) (hg : ∀ n, N≤n → g n=0) :
    ∀ n, M≤n → corrected N M g n=0 := by
  intro n hn
  have hi : n∉Finset.Ico N M := fun h => (not_lt_of_ge hn) (Finset.mem_Ico.mp h).2
  simp [corrected,correction,hi,hg n (hNM.trans hn)]

/-- The exact true weighted energy paid by the distant compensator
equals |S|²/R. -/
theorem actual_correction_energy (N M : ℕ) (g : ℕ → ℂ)
    (hR : 0<remoteResistance N M) :
    (∑' k : ℕ, weight k*‖correction N M g k‖^2)=
      ‖total N g‖^2/remoteResistance N M := by
  rw [tsum_eq_sum (s:=Finset.Ico N M)
    (fun k hk => by simp [correction,hk])]
  have he : ∀ k∈Finset.Ico N M, weight k*‖correction N M g k‖^2 =
      (weight k)⁻¹*(‖total N g‖^2/(remoteResistance N M)^2) := by
    intro k hk
    rw [correction,if_pos hk,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp [(weight_pos k).ne',hR.ne']
    <;> ring
  rw [Finset.sum_congr rfl he, ← Finset.sum_mul]
  change remoteResistance N M*(‖total N g‖^2/(remoteResistance N M)^2)=_
  field_simp [hR.ne']

/-- Reconstruction at the actual endpoint chi_0=0 from a zero-sum
finite gradient. This is the physical half-lattice input, not a
formal edge vector without a vertex preimage. -/
noncomputable def reconstruct (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((Real.sqrt (n:ℝ))⁻¹ : ℝ) • total n g
theorem reconstruct_chi (g : ℕ → ℂ) (n : ℕ) :
    (Real.sqrt (n:ℝ):ℝ) • reconstruct g n = total n g := by
  by_cases hn : n=0
  · simp [hn,reconstruct,total]
  · have h : 0<Real.sqrt (n:ℝ) :=
      Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    rw [reconstruct,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem reconstruct_gradient (g : ℕ → ℂ) (n : ℕ) :
    (Real.sqrt ((n+1:ℕ):ℝ):ℝ) • reconstruct g (n+1)-
      (Real.sqrt (n:ℝ):ℝ) • reconstruct g n = g n := by
  rw [reconstruct_chi,reconstruct_chi]
  unfold total
  rw [Finset.sum_range_succ]
  abel

theorem reconstruct_finite (M : ℕ) (g : ℕ → ℂ)
    (hzero : total M g=0) (hfin : ∀ n, M≤n → g n=0) :
    ∀ n, M≤n → reconstruct g n=0 := by
  intro n hn
  have he : total n g=total M g := by
    unfold total
    symm
    apply Finset.sum_subset
    · exact fun i hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hn)
    · intro i hi hnot
      exact hfin i (Nat.le_of_not_gt (fun h => hnot (Finset.mem_range.mpr h)))
  simp [reconstruct,he,hzero]

/-- Full finite-core density statement in the actual weighted edge
energy. Every finite gradient is approximable arbitrarily closely
by the physical gradient of an actual finite-support vertex input. -/
theorem actual_weighted_gradient_density (c : ℝ) (g : ℕ → ℂ) (N : ℕ)
    (hc : 0<c) (hg : ∀ n, N≤n → g n=0) (ε : ℝ) (hε : 0<ε) :
    ∃ f : ℕ → ℂ, (∃ M, ∀ n, M≤n → f n=0) ∧
      (∑' k : ℕ,c*weight k*
        ‖(Real.sqrt ((k+1:ℕ):ℝ):ℝ) • f (k+1)-
        (Real.sqrt (k:ℝ):ℝ) • f k-g k‖^2)<ε := by
  obtain ⟨M,hNM,hR⟩ := actual_remote_resistance_unbounded N (c*‖total N g‖^2/ε)
  have hr : 0<remoteResistance N M := (by positivity :
    0≤c*‖total N g‖^2/ε).trans_lt hR
  let G := corrected N M g
  refine ⟨reconstruct G, ⟨M,reconstruct_finite M G
    (actual_corrected_total N M g hNM.le hr hg)
    (actual_corrected_support N M g hNM.le hg)⟩,?_⟩
  simp_rw [reconstruct_gradient,show ∀ k, G k-g k=correction N M g k by
    intro k; dsimp [G,corrected]; abel, mul_assoc]
  rw [tsum_mul_left,actual_correction_energy N M g hr]
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ hr).2 (by
    have hh := (div_lt_iff₀ hε).1 hR
    nlinarith)

#print axioms actual_remote_resistance
#print axioms actual_correction_energy
#print axioms reconstruct_gradient
#print axioms actual_weighted_gradient_density
end LQG.Phenomenology.HybridMSOriginalGradientDensityRepair
