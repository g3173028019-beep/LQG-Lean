import LQG.SpinFoam.RepairNativeBoxCutoff
import LQG.SpinFoam.RepairNativeReflectionParity
import LQG.SpinFoam.RepairMelonCutoffAbel

/-! Complete unrestricted half amplitudes on the true global reflection cut.
The shared physical label Xi is counted once; both unshared private histories
are independently restored. The local reflected product identity includes
the original half-face sqrt(d) factors. Absolute convergence of the full
original history series implies each half's absolute sum, then the exact
positive full Gram. This does not assume strict nonvanishing. -/
namespace LQG.SpinFoam.RepairNativeReflectionGram
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 250000

variable {Xi : Type*} {H : Xi→Type*}
abbrev History (H : Xi→Type*) := Σ x, H x × H x
def halfCoefficient (a : (x : Xi)→H x→ℂ) (x : Xi) : ℂ := ∑' y, a x y
def originalPair (a : (x : Xi)→H x→ℂ) (q : History H) : ℂ :=
  conj (a q.1 q.2.1)*a q.1 q.2.2
def reflectedAmplitude (a : (x : Xi)→H x→ℂ) : ℂ := ∑' q,originalPair a q

lemma fiber_absolute (a : (x : Xi)→H x→ℂ)
    (ha : Summable (fun q=>‖originalPair a q‖)) (x : Xi) :
    Summable (fun q : H x × H x => ‖a x q.1‖*‖a x q.2‖) := by
  have h := (summable_sigma_of_nonneg (fun q => norm_nonneg (originalPair a q))).1 ha
  simpa [originalPair,norm_mul,norm_conj] using h.1 x

/-- No assumption of half summability is needed. A nonzero private
history in one reflected half gives a fixed positive factor; if no such
history exists the entire half vanishes. -/
lemma half_absolute (a : (x : Xi)→H x→ℂ)
    (ha : Summable (fun q=>‖originalPair a q‖)) (x : Xi) :
    Summable (fun y=>‖a x y‖) := by
  classical
  by_cases h : ∃ y,a x y≠0
  · obtain ⟨y,hy⟩ := h
    have hf := (summable_prod_of_nonneg (f:=fun q : H x × H x => ‖a x q.1‖*‖a x q.2‖)
      (fun q => mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 (fiber_absolute a ha x)
    exact (summable_mul_left_iff (norm_ne_zero_iff.mpr hy)).1 (hf.1 y)
  · have hz (y : H x) : a x y=0 := by
      by_contra hn
      exact h ⟨y,hn⟩
    simp [hz]

lemma original_pair_fiber_eq (a : (x : Xi)→H x→ℂ)
    (ha : Summable (fun q=>‖originalPair a q‖)) (x : Xi) :
    (∑' q : H x × H x,conj (a x q.1)*a x q.2) =
      conj (halfCoefficient a x)*halfCoefficient a x := by
  have hf : Summable (fun q : H x × H x => conj (a x q.1)*a x q.2) :=
    (show Summable (fun q : H x × H x=>‖conj (a x q.1)*a x q.2‖) by
      simp_rw [norm_mul,norm_conj]
      exact fiber_absolute a ha x).of_norm
  have hf' : ∀y:H x,Summable (fun z:H x=>conj (a x y)*a x z):=
    fun y=>(half_absolute a ha x).of_norm.mul_left _
  rw [hf.tsum_prod' hf']
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]
  unfold halfCoefficient
  have hh : (∑' y:H x,conj (a x y)) = conj (∑' y:H x,a x y) := by
    simpa only [Complex.conjCLE_apply] using (Complex.conjCLE.map_tsum (f:=fun y:H x=>a x y)).symm
  rw [hh]

/-- Exact Gram of the full original reflected scalar after every
internal history and all shared data have been restored. -/
theorem original_reflection_gram (a : (x : Xi)→H x→ℂ)
    (ha : Summable (fun q=>‖originalPair a q‖)) :
    reflectedAmplitude a = ∑' x,conj (halfCoefficient a x)*halfCoefficient a x := by
  unfold reflectedAmplitude
  have hF(x:Xi):Summable (fun q:H x×H x=>originalPair a ⟨x,q⟩) := by
    apply Summable.of_norm
    simpa [originalPair,norm_mul,norm_conj] using fiber_absolute a ha x
  rw [ha.of_norm.tsum_sigma' hF]
  exact tsum_congr (fun x=>original_pair_fiber_eq a ha x)

theorem complete_reflection_re_nonneg (a : (x : Xi)→H x→ℂ)
    (ha : Summable (fun q=>‖originalPair a q‖)) : 0 ≤ (reflectedAmplitude a).re := by
  have hs := (summable_sigma_of_nonneg (fun q=>norm_nonneg (originalPair a q))).1 ha
  have hb : Summable (fun x=>conj (halfCoefficient a x)*halfCoefficient a x) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hs.2
    intro x
    rw [←original_pair_fiber_eq a ha]
    exact norm_tsum_le_tsum_norm (by simp_rw [norm_mul,norm_conj]; exact fiber_absolute a ha x)
  rw [original_reflection_gram a ha]
  have hh := Complex.reCLM.map_tsum hb
  change 0≤Complex.reCLM (∑'x,conj (halfCoefficient a x)*halfCoefficient a x)
  rw [hh]
  exact tsum_nonneg (fun x => by
    change 0≤(conj (halfCoefficient a x)*halfCoefficient a x).re
    rw [←normSq_eq_conj_mul_self,Complex.ofReal_re]
    exact normSq_nonneg _)

#print axioms half_absolute
#print axioms original_reflection_gram
#print axioms complete_reflection_re_nonneg
end
end LQG.SpinFoam.RepairNativeReflectionGram
