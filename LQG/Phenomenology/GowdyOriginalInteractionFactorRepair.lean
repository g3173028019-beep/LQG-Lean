import LQG.Phenomenology.GowdyOriginalFockRepair
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Original Gowdy normalized Fock interaction bounded middle factor.
Construct from the actual occupation creation/annihilation coefficient maps
and proved H₀ graph estimate; the weighted infinite families lie in l²
and give a bounded selfadjoint operator on the original Fock space. -/
namespace LQG.Phenomenology.GowdyOriginalInteractionFactorRepair
open GowdyOriginalFockRepair
set_option maxHeartbeats 1200000
open scoped BigOperators ENNReal InnerProductSpace
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
abbrev RowFock := lp (fun _ : ℕ => Fock) 2

noncomputable def annVec (m : Mode) (f : Fock) : Fock :=
  ⟨annihilate m f, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (original_annihilation_graph m f).1)⟩
noncomputable def creVec (m : Mode) (f : Fock) : Fock :=
  ⟨create m f, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (original_creation_graph m f).1)⟩

theorem annVec_norm_sq (m : Mode) (f : Fock) :
    ‖annVec m f‖^2 = ∑' q : Occ, numberTerm f m q := by
  rw [← fock_norm_sq]
  exact (original_annihilation_graph m f).2
theorem creVec_norm_sq (m : Mode) (f : Fock) :
    ‖creVec m f‖^2 = (∑' q : Occ, numberTerm f m q)+(∑' q : Occ, ‖normalized f q‖^2) := by
  rw [← fock_norm_sq]
  exact (original_creation_graph m f).2

/-- The actual all-occupation normalized annihilation map is linear. -/
noncomputable def annMap (m : Mode) : Fock →ₗ[ℂ] Fock where
  toFun := annVec m
  map_add' f g := by
    apply lp.ext
    funext q
    change annihilate m (f+g) q = annihilate m f q+annihilate m g q
    simp only [annihilate, normalized]
    rw [show (f+g) (m ::ₘ q) = f (m ::ₘ q)+g (m ::ₘ q) by rfl]
    simp only [smul_add]
  map_smul' c f := by
    apply lp.ext
    funext q
    change annihilate m (c • f) q = c • annihilate m f q
    simp only [annihilate, normalized]
    rw [show (c • f) (m ::ₘ q) = c • f (m ::ₘ q) by rfl]
    rw [smul_comm _ c _, smul_comm _ c _]

/-- The actual normalized creation map is linear, including its exact
zero rows for configurations that contain no particle in the mode. -/
noncomputable def creMap (m : Mode) : Fock →ₗ[ℂ] Fock where
  toFun := creVec m
  map_add' f g := by
    apply lp.ext
    funext q
    change create m (f+g) q = create m f q+create m g q
    by_cases h : m∈q
    · simp only [create, if_pos h, normalized]
      rw [show (f+g) (q.erase m) = f (q.erase m)+g (q.erase m) by rfl]
      simp only [smul_add]
    · simp [create, h]
  map_smul' c f := by
    apply lp.ext
    funext q
    change create m (c • f) q = c • create m f q
    by_cases h : m∈q
    · simp only [create, if_pos h, normalized]
      rw [show (c • f) (q.erase m) = c • f (q.erase m) by rfl]
      rw [smul_comm _ c _, smul_comm _ c _]
    · simp [create, h]

def mFreq (n : ℕ) : ℝ := (n : ℝ)+1
lemma mFreq_one (n : ℕ) : 1 ≤ mFreq n := by unfold mFreq; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
lemma mFreq_pos (n : ℕ) : 0 < mFreq n := zero_lt_one.trans_le (mFreq_one n)

theorem actual_sign_energy (b : Bool) (f : Fock) :
    Summable (fun n : ℕ => mFreq n * ‖annMap (n,b) f‖^2) ∧
      (∑' n : ℕ, mFreq n * ‖annMap (n,b) f‖^2) ≤ ‖f‖^2 := by
  obtain ⟨hrows,hcols,hbound⟩ := weighted_number_total f
  have hinj : Function.Injective (fun n : ℕ => (n,b)) := fun a b h => congrArg Prod.fst h
  have hs := hcols.comp_injective hinj
  have he : ∀ n : ℕ, mFreq n * ‖annMap (n,b) f‖^2 =
      ∑' q : Occ, weightedNumber f (n,b) q := by
    intro n
    change mFreq n * ‖annVec (n,b) f‖^2 = _
    rw [annVec_norm_sq, ← tsum_mul_left]
    apply tsum_congr
    intro q
    unfold mFreq weightedNumber numberTerm freq
    ring
  refine ⟨hs.congr (fun n => (he n).symm), ?_⟩
  simp_rw [he]
  exact (hs.tsum_le_tsum_of_inj (fun n : ℕ => (n,b)) hinj
    (fun m _ => tsum_nonneg (fun q => weightedNumber_nonneg f m q))
    (fun _ => le_rfl) hcols).trans hbound

noncomputable def wAnn (n : ℕ) : ℝ := Real.sqrt (mFreq n)
noncomputable def wDiag (n : ℕ) : ℝ := 1/Real.sqrt (mFreq n)
noncomputable def wCre (n : ℕ) : ℝ := 1/(mFreq n*Real.sqrt (mFreq n))

lemma wAnn_sq (n : ℕ) : wAnn n ^ 2 = mFreq n :=
  Real.sq_sqrt (mFreq_pos n).le
lemma wDiag_sq (n : ℕ) : wDiag n ^ 2 = 1/mFreq n := by
  rw [wDiag, div_pow, one_pow, Real.sq_sqrt (mFreq_pos n).le]
lemma wCre_sq (n : ℕ) : wCre n ^ 2 = 1/mFreq n ^ 3 := by
  rw [wCre, div_pow, one_pow, mul_pow, Real.sq_sqrt (mFreq_pos n).le]
  ring
lemma wPair (n : ℕ) : wAnn n*wCre n = 1/mFreq n := by
  unfold wAnn wCre
  field_simp [(mFreq_pos n).ne', (Real.sqrt_pos.2 (mFreq_pos n)).ne']

lemma weighted_norm_sq (w : ℝ) (f : Fock) :
    ‖(w : ℂ) • f‖^2 = w^2*‖f‖^2 := by
  simp [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Actual annihilation √m weighted rows in the full Fock direct sum. -/
theorem ann_weight_bound (b : Bool) (f : Fock) :
    Summable (fun n : ℕ => ‖(wAnn n : ℂ) • annMap (n,b) f‖^2) ∧
      (∑' n : ℕ, ‖(wAnn n : ℂ) • annMap (n,b) f‖^2) ≤ ‖f‖^2 := by
  simpa only [weighted_norm_sq, wAnn_sq] using actual_sign_energy b f

lemma inv_m_le_m (n : ℕ) : 1/mFreq n ≤ mFreq n := by
  apply (div_le_iff₀ (mFreq_pos n)).2
  nlinarith [mFreq_one n, sq_nonneg (mFreq n-1)]
lemma inv_mcube_le_m (n : ℕ) : 1/mFreq n ^ 3 ≤ mFreq n := by
  apply (div_le_iff₀ (pow_pos (mFreq_pos n) 3)).2
  have h : 1 ≤ mFreq n ^ 3 := one_le_pow₀ (mFreq_one n)
  exact (mFreq_one n).trans (by simpa using mul_le_mul_of_nonneg_left h (mFreq_pos n).le)

/-- The actual diagonal 1/m number terms are controlled by the original H₀
energy on both signs. -/
theorem diag_weight_bound (b : Bool) (f : Fock) :
    Summable (fun n : ℕ => ‖(wDiag n : ℂ) • annMap (n,b) f‖^2) ∧
      (∑' n : ℕ, ‖(wDiag n : ℂ) • annMap (n,b) f‖^2) ≤ ‖f‖^2 := by
  obtain ⟨hs,hE⟩ := actual_sign_energy b f
  have h : ∀ n, ‖(wDiag n : ℂ) • annMap (n,b) f‖^2 ≤
      mFreq n*‖annMap (n,b) f‖^2 := by
    intro n
    rw [weighted_norm_sq, wDiag_sq]
    exact mul_le_mul_of_nonneg_right (inv_m_le_m n) (sq_nonneg _)
  have hsum := hs.of_nonneg_of_le (fun n => sq_nonneg _) h
  exact ⟨hsum,(hsum.tsum_le_tsum h hs).trans hE⟩

noncomputable def zetaThree : ℝ := ∑' n : ℕ, 1/mFreq n^3
lemma summable_inv_mcube : Summable (fun n : ℕ => 1/mFreq n^3) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ)^3)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  simpa only [mFreq, Nat.cast_add, Nat.cast_one, one_div] using
    (summable_nat_add_iff 1).mpr hs
lemma zetaThree_nonneg : 0 ≤ zetaThree := tsum_nonneg (fun n : ℕ => div_nonneg zero_le_one (pow_nonneg (mFreq_pos n).le _))

/-- The actual m^-3 creation norm estimate. The vacuum +1 in the exact
creation graph is paid by the convergent zeta(3), while the number columns
are paid by the true signed-mode H₀ moment. -/
theorem cre_weight_bound (b : Bool) (f : Fock) :
    Summable (fun n : ℕ => ‖(wCre n : ℂ) • creMap (n,b) f‖^2) ∧
      (∑' n : ℕ, ‖(wCre n : ℂ) • creMap (n,b) f‖^2) ≤
        (1+zetaThree)*‖f‖^2 := by
  obtain ⟨hs,hE⟩ := actual_sign_energy b f
  have h0 := (normalized_square_bound f).2
  have hn : ∀ n : ℕ, ‖(wCre n : ℂ) • creMap (n,b) f‖^2 ≤
      mFreq n*‖annMap (n,b) f‖^2 + (1/mFreq n^3)*‖f‖^2 := by
    intro n
    rw [weighted_norm_sq, wCre_sq]
    change (1/mFreq n^3)*‖creVec (n,b) f‖^2 ≤
      mFreq n*‖annVec (n,b) f‖^2 + (1/mFreq n^3)*‖f‖^2
    rw [creVec_norm_sq, mul_add, ← annVec_norm_sq]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (inv_mcube_le_m n) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left h0 (div_nonneg zero_le_one (pow_nonneg (mFreq_pos n).le _)))
  have hdom := hs.add (summable_inv_mcube.mul_right (‖f‖^2))
  have hsum := hdom.of_nonneg_of_le (fun n => sq_nonneg _) hn
  refine ⟨hsum,(hsum.tsum_le_tsum hn hdom).trans ?_⟩
  rw [hs.tsum_add (summable_inv_mcube.mul_right (‖f‖^2)), tsum_mul_right]
  change _ + zetaThree*‖f‖^2 ≤ _
  linarith

/-- Turn actual square-summable oscillator rows into the ordinary l²
Hilbert output, with no boundedness claim about the individual bare
unweighted creation and annihilation operators. -/
noncomputable def rowVector (w : ℕ → ℝ) (A : ℕ → Fock →ₗ[ℂ] Fock)
    (hs : ∀ f, Summable (fun n => ‖(w n : ℂ) • A n f‖^2)) (f : Fock) : RowFock :=
  ⟨fun n => (w n : ℂ) • A n f, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs f)⟩

noncomputable def rowLinear (w : ℕ → ℝ) (A : ℕ → Fock →ₗ[ℂ] Fock)
    (hs : ∀ f, Summable (fun n => ‖(w n : ℂ) • A n f‖^2)) : Fock →ₗ[ℂ] RowFock where
  toFun := rowVector w A hs
  map_add' f g := by
    apply lp.ext
    funext n
    change (w n : ℂ) • A n (f+g) = (w n : ℂ) • A n f+(w n : ℂ) • A n g
    rw [map_add, smul_add]
  map_smul' c f := by
    apply lp.ext
    funext n
    change (w n : ℂ) • A n (c • f) = c • ((w n : ℂ) • A n f)
    rw [map_smul, smul_comm]

noncomputable def rowBounded (w : ℕ → ℝ) (A : ℕ → Fock →ₗ[ℂ] Fock)
    (hs : ∀ f, Summable (fun n => ‖(w n : ℂ) • A n f‖^2))
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ f, (∑' n, ‖(w n : ℂ) • A n f‖^2) ≤ C*‖f‖^2) :
    Fock →L[ℂ] RowFock :=
  (rowLinear w A hs).mkContinuous (Real.sqrt C) (fun f => by
    have hl : ‖rowLinear w A hs f‖^2 = ∑' n, ‖(w n : ℂ) • A n f‖^2 := by
      calc
        ‖rowLinear w A hs f‖^2 = ‖rowVector w A hs f‖^2 := rfl
        _ = ∑' n : ℕ, ‖rowVector w A hs f n‖^2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (rowVector w A hs f)
        _ = _ := rfl
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [hl, mul_pow, Real.sq_sqrt hC]
    exact hb f)

noncomputable def diagRows (b : Bool) : Fock →L[ℂ] RowFock :=
  rowBounded wDiag (fun n => annMap (n,b)) (fun f => (diag_weight_bound b f).1)
    1 zero_le_one (fun f => by simpa using (diag_weight_bound b f).2)
noncomputable def annRows (b : Bool) : Fock →L[ℂ] RowFock :=
  rowBounded wAnn (fun n => annMap (n,b)) (fun f => (ann_weight_bound b f).1)
    1 zero_le_one (fun f => by simpa using (ann_weight_bound b f).2)
noncomputable def creRows (b : Bool) : Fock →L[ℂ] RowFock :=
  rowBounded wCre (fun n => creMap (n,b)) (fun f => (cre_weight_bound b f).1)
    (1+zetaThree) (by linarith [zetaThree_nonneg]) (fun f => (cre_weight_bound b f).2)

/-- The actual bounded selfadjoint middle factor represented by the
normalized H_int form. One positive and one negative diagonal term, and
both actual ±m pair terms, exactly reproduce the original interaction. -/
noncomputable def interactionFactor : Fock →L[ℂ] Fock :=
  (diagRows true).adjoint.comp (diagRows true) +
  (diagRows false).adjoint.comp (diagRows false) +
  (annRows true).adjoint.comp (creRows false) +
  (creRows false).adjoint.comp (annRows true)

lemma inner_real_weights (r s : ℝ) (u v : Fock) :
    ⟪(r : ℂ) • u,(s : ℂ) • v⟫_ℂ = (r*s) • ⟪u,v⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right]
  change (starRingEnd ℂ) (r : ℂ) * ((s : ℂ)*⟪u,v⟫_ℂ) = _
  rw [Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_mul]
  ring

theorem interactionFactor_pairing (x y : Fock) :
    ⟪x, interactionFactor y⟫_ℂ =
      (∑' n : ℕ, (1/mFreq n) • ⟪annVec (n,true) x, annVec (n,true) y⟫_ℂ) +
      (∑' n : ℕ, (1/mFreq n) • ⟪annVec (n,false) x, annVec (n,false) y⟫_ℂ) +
      (∑' n : ℕ, (1/mFreq n) • ⟪annVec (n,true) x, creVec (n,false) y⟫_ℂ) +
      (∑' n : ℕ, (1/mFreq n) • ⟪creVec (n,false) x, annVec (n,true) y⟫_ℂ) := by
  change ⟪x, (diagRows true).adjoint ((diagRows true) y) +
    (diagRows false).adjoint ((diagRows false) y) +
    (annRows true).adjoint ((creRows false) y) +
    (creRows false).adjoint ((annRows true) y)⟫_ℂ = _
  simp only [inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  have hd (b : Bool) : ⟪diagRows b x, diagRows b y⟫_ℂ =
      ∑' n : ℕ, (1/mFreq n) • ⟪annVec (n,b) x, annVec (n,b) y⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    change ⟪(wDiag n : ℂ) • annVec (n,b) x,(wDiag n : ℂ) • annVec (n,b) y⟫_ℂ = _
    rw [inner_real_weights, ← pow_two, wDiag_sq]
  have ha : ⟪annRows true x, creRows false y⟫_ℂ =
      ∑' n : ℕ, (1/mFreq n) • ⟪annVec (n,true) x, creVec (n,false) y⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    change ⟪(wAnn n : ℂ) • annVec (n,true) x,(wCre n : ℂ) • creVec (n,false) y⟫_ℂ = _
    rw [inner_real_weights, wPair]
  have hc : ⟪creRows false x, annRows true y⟫_ℂ =
      ∑' n : ℕ, (1/mFreq n) • ⟪creVec (n,false) x, annVec (n,true) y⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    change ⟪(wCre n : ℂ) • creVec (n,false) x,(wAnn n : ℂ) • annVec (n,true) y⟫_ℂ = _
    rw [inner_real_weights, mul_comm (wCre n), wPair]
  rw [hd true, hd false, ha, hc]

theorem interactionFactor_selfadjoint : interactionFactor.adjoint = interactionFactor := by
  simp only [interactionFactor, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  abel

#print axioms actual_sign_energy
#print axioms cre_weight_bound
#print axioms diag_weight_bound
#print axioms interactionFactor_pairing
#print axioms interactionFactor_selfadjoint
end LQG.Phenomenology.GowdyOriginalInteractionFactorRepair
