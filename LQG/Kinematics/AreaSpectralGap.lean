import LQG.Kinematics.TransverseArea
import LQG.Kinematics.DiagonalResolvent
/-! Spectral gap in the operator sense, not just a list of eigenmodes.
Every real parameter not attained by a transverse finite-graph area weight
has a bounded everywhere-defined inverse after shifting; below any cutoff
there are only finitely many distinct area values. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.Area
open Finset PW LQG.Kinematics.Diagonal
variable {E : Type*} [Fintype E]
theorem signed_resolvent (p : Finset E) (k t δ : ℝ) (hδ : 0<δ)
    (sep : ∀ s, δ≤|k*weight p s-t|) (v : Space E) :
    ∃ x : (observable p k).domain, observable p k x - (t:ℂ) • x.val = v ∧
      ‖x.val‖ ≤ δ⁻¹*‖v‖ ∧ ∀ u : (observable p k).domain,
        observable p k u - (t:ℂ) • u.val = v → u=x := by
  apply solve_shift (basis E) (fun s => k*weight p s) (t:ℂ) δ hδ _ v
  intro i; rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact sep i

theorem open_gap (p : Finset E) (k t : ℝ) (hk : 0<k) (ht : 0<t) (hlt : t < k*(Real.sqrt 3/2)) (v : Space E) :
    ∃ x : (observable p k).domain, observable p k x - (t:ℂ) • x.val = v ∧
      ‖x.val‖ ≤ (min t (k*(Real.sqrt 3 / 2)-t))⁻¹*‖v‖ ∧ ∀ u : (observable p k).domain,
        observable p k u - (t:ℂ) • u.val = v → u=x := by
  apply signed_resolvent _ _ _ _ (lt_min ht (sub_pos.mpr hlt)) _ v
  intro s; obtain h|h := gap p s
  · simpa [h,abs_of_pos ht] using min_le_left t (k*(Real.sqrt 3/2)-t)
  · have H := mul_le_mul_of_nonneg_left h hk.le
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

theorem spin_le_magnitude (n : ℕ) : n/2 ≤ Real.sqrt (rad n) := by
  have h : 0 ≤ (n:ℝ)/2 := by positivity
  rw [← Real.sqrt_sq h]
  apply Real.sqrt_le_sqrt
  unfold rad; nlinarith

theorem locally_finite (p : Finset E) (R : ℝ) :
    ∃ L : Finset ℝ, ∀ s : E→Label, weight p s ≤ R → weight p s ∈ L := by
  classical
  obtain ⟨K,hK⟩ := exists_nat_gt (2*R)
  let eval (f : p → Fin K) : ℝ := ∑ e : p, Real.sqrt (rad (f e).val)
  refine ⟨univ.image eval,?_⟩
  intro s hs
  have bound (i : p) : (s i.val).twiceJ < K := by
    have le := single_le_sum (f := fun e => Real.sqrt (rad (s e).twiceJ)) (fun e _ => Real.sqrt_nonneg _) i.property
    have h := (spin_le_magnitude _).trans (le.trans hs)
    exact_mod_cast (show ((s i.val).twiceJ : ℝ) < K by linarith)
  let chosen (i : p) : Fin K := ⟨_,bound i⟩
  apply mem_image.mpr
  exact ⟨chosen,mem_univ _,by
    change (∑ e : p, Real.sqrt (rad (s e.val).twiceJ)) =
      ∑ e ∈ p, Real.sqrt (rad (s e).twiceJ)
    exact Finset.sum_bij (fun i _ => i.val) (fun i _ => i.property)
      (fun i _ j _ h => Subtype.ext h) (fun e he => ⟨⟨e,he⟩,mem_univ _,rfl⟩)
      (fun _ _ => rfl)⟩

private theorem finite_sep (L : Finset ℝ) (t : ℝ) :
    ∃ d : ℝ, 0<d ∧ d≤1 ∧ ∀ z∈L, z≠t → d≤|z-t| := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,le_rfl,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,h1,hp⟩ := ih
    by_cases h : a=t
    · exact ⟨d,hd,h1,by intro z hz hu; rcases mem_insert.mp hz with rfl|hs; exact (hu h).elim; exact hp _ hs hu⟩
    · refine ⟨min d |a-t|,lt_min hd (abs_pos.mpr (sub_ne_zero.mpr h)),(min_le_left _ _).trans h1,?_⟩
      intro z hz hz'; rcases mem_insert.mp hz with rfl|hs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hp _ hs hz')

theorem no_hidden_spectrum (p : Finset E) (t : ℝ) (not_mode : ∀ s, weight p s ≠ t) :
    ∃ d : ℝ, 0 < d ∧ ∀ v : Space E, ∃ x : (observable p 1).domain,
      observable p 1 x - (t:ℂ) • x.val = v ∧ ‖x.val‖ ≤ d⁻¹*‖v‖ ∧
      ∀ u : (observable p 1).domain, observable p 1 u - (t:ℂ) • u.val = v → u=x := by
  obtain ⟨L,hL⟩ := locally_finite p (t+1)
  obtain ⟨d,hd,h1,hs⟩ := finite_sep L t
  refine ⟨d,hd,fun v => signed_resolvent p 1 t d hd (fun s => ?_) v⟩
  rw [one_mul]
  by_cases h : weight p s ≤ t+1
  · exact hs _ (hL _ h) (not_mode s)
  · rw [abs_of_nonneg (by linarith)]; linarith

#print axioms open_gap
#print axioms locally_finite
#print axioms no_hidden_spectrum
end LQG.Kinematics.Graph.Spin.Area
