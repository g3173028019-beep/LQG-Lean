import LQG.Phenomenology.HybridMSModeSeriesRepair
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Floor.Ring

/-! Original normalized massive MS torus: physical oscillator labels are
nonzero integer triples with a fixed finite polarization/real-mode label.
The frequency is the actual Euclidean momentum norm in units l₀=2π.
This proves the cubic bound from the integer lattice (not a free growth
hypothesis) and specializes the preceding checked all-mode series. -/

namespace LQG.Phenomenology.HybridMSTorusLatticeRepair
open scoped BigOperators

abbrev TorusMode (d : ℕ) := ℤ × ℤ × ℤ × Fin d

noncomputable def frequency {d : ℕ} (a : TorusMode d) : ℝ :=
  Real.sqrt ((a.1 : ℝ)^2 + (a.2.1 : ℝ)^2 + (a.2.2.1 : ℝ)^2)

/-- Each genuine integer momentum coordinate is bounded by the mode's
physical torus frequency. -/
theorem coordinate_le_frequency {d : ℕ} (a : TorusMode d) :
    |(a.1 : ℝ)| ≤ frequency a ∧
    |(a.2.1 : ℝ)| ≤ frequency a ∧
    |(a.2.2.1 : ℝ)| ≤ frequency a := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith [sq_nonneg (a.2.1 : ℝ), sq_nonneg (a.2.2.1 : ℝ)]
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith [sq_nonneg (a.1 : ℝ), sq_nonneg (a.2.2.1 : ℝ)]
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith [sq_nonneg (a.1 : ℝ), sq_nonneg (a.2.1 : ℝ)]

/-- The inhomogeneous spectrum excludes the zero triple; the normalized
torus frequency is therefore at least one. -/
theorem frequency_one_le {d : ℕ} (a : TorusMode d)
    (hnz : a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2.1 ≠ 0) :
    1 ≤ frequency a := by
  obtain ⟨ha,hb,hc⟩ := coordinate_le_frequency a
  rcases hnz with hn | hn | hn
  · exact (show (1 : ℝ) ≤ |(a.1 : ℝ)| by exact_mod_cast Int.one_le_abs hn).trans ha
  · exact (show (1 : ℝ) ≤ |(a.2.1 : ℝ)| by exact_mod_cast Int.one_le_abs hn).trans hb
  · exact (show (1 : ℝ) ≤ |(a.2.2.1 : ℝ)| by exact_mod_cast Int.one_le_abs hn).trans hc

/-- A frequency-ordered enumeration of the actual integer momentum labels
has a cubic prefix bound, even with finite physical multiplicity. The
constant 125 is deliberately crude: the integer cube at ceiling R has
2 ceil(R)+1 ≤ 5R sites on each edge for R≥1. No high-frequency count
assumption appears in the statement. -/
theorem actual_torus_cubic_prefix {d : ℕ} (a : ℕ → TorusMode d)
    (hinj : Function.Injective a)
    (hnz : ∀ n, (a n).1 ≠ 0 ∨ (a n).2.1 ≠ 0 ∨ (a n).2.2.1 ≠ 0)
    (hmono : Monotone (fun n => frequency (a n))) :
    ∀ n : ℕ, (n : ℝ)+1 ≤ (125 * (d : ℝ)) * frequency (a n)^3 := by
  classical
  intro n
  let R : ℤ := ⌈frequency (a n)⌉
  let box : Finset ℤ := Finset.Icc (-R) R
  let cube : Finset (TorusMode d) := box.product (box.product (box.product Finset.univ))
  have hωone := frequency_one_le (a n) (hnz n)
  have hceil : frequency (a n) ≤ (R : ℝ) := Int.le_ceil _
  have hR0 : (0 : ℤ) ≤ R := by exact_mod_cast (show (0 : ℝ) ≤ (R : ℝ) by linarith)
  have hmem (x : ℤ) (hx : |(x : ℝ)| ≤ frequency (a n)) : x ∈ box := by
    have hh := abs_le.mp (hx.trans hceil)
    change x ∈ Finset.Icc (-R) R
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩
  have hsub : (Finset.range (n+1)).image a ⊆ cube := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨h1,h2,h3⟩ := coordinate_le_frequency (a i)
    have h1' := hmem (a i).1 (h1.trans (hmono hin))
    have h2' := hmem (a i).2.1 (h2.trans (hmono hin))
    have h3' := hmem (a i).2.2.1 (h3.trans (hmono hin))
    change a i ∈ box.product (box.product (box.product Finset.univ))
    simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨h1',h2',h3'⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  change n+1 ≤ (box.product (box.product (box.product (Finset.univ : Finset (Fin d))))).card at hcard
  simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
  have hbz : (box.card : ℤ) = R+1-(-R) := by
    change ((Finset.Icc (-R) R).card : ℤ) = _
    apply Int.card_Icc_of_le
    omega
  have hbr := congrArg (fun z : ℤ => (z : ℝ)) hbz
  push_cast at hbr
  have hb : (box.card : ℝ) ≤ 5*frequency (a n) := by
    have hceil' : (R : ℝ) < frequency (a n)+1 := Int.ceil_lt_add_one _
    linarith
  have hreal : (n : ℝ)+1 ≤
      (box.card : ℝ)*((box.card : ℝ)*((box.card : ℝ)*(d : ℝ))) := by
    exact_mod_cast hcard
  calc
    (n : ℝ)+1 ≤ (box.card : ℝ)*((box.card : ℝ)*((box.card : ℝ)*(d : ℝ))) := hreal
    _ = (d : ℝ)*(box.card : ℝ)^3 := by ring
    _ ≤ (d : ℝ)*(5*frequency (a n))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hb 3
    _ = (125*(d : ℝ))*frequency (a n)^3 := by ring

/-- The actual massive MS nonzero momentum enumeration, including all finite
polarization multiplicities, meets the previous all-mode convergence
theorems. Both new-mode and noncommuting old-mode leakage majorants are
genuinely summable on this original infinite lattice. -/
theorem actual_torus_uv_series {d : ℕ} (a : ℕ → TorusMode d)
    (hd : 0 < d) (hinj : Function.Injective a)
    (hnz : ∀ n, (a n).1 ≠ 0 ∨ (a n).2.1 ≠ 0 ∨ (a n).2.2.1 ≠ 0)
    (hmono : Monotone (fun n => frequency (a n)))
    (δ η : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/4) (hη : 0 < η) :
    let ω := fun n => frequency (a n)
    Summable (fun n => ω n ^ (-4+2*δ)) ∧
    Summable (fun n => ω n ^ (-3-2*η)) ∧
    Summable (fun n => ω n ^ (-7+2*δ)) ∧
    Summable (fun n => ω n ^ (-4+4*δ)) ∧
    Summable (fun n => ω n ^ (-5+2*δ)) ∧
    Summable (fun k => ω k ^ (-4+2*δ) *
      (1+∑ i ∈ Finset.range k, ω i ^ (-3+2*δ))) := by
  let ω := fun n => frequency (a n)
  have hω : ∀ n, 1 ≤ ω n := fun n => frequency_one_le (a n) (hnz n)
  have hC : 0 < 125*(d : ℝ) := by positivity
  have hc := actual_torus_cubic_prefix a hinj hnz hmono
  obtain ⟨h1,h2,h3,h4,h5⟩ := HybridMSModeSeriesRepair.actual_common_form_power_series
    ω (125*(d : ℝ)) δ η (fun n => zero_lt_one.trans_le (hω n)) hC hc hδ hδ' hη
  exact ⟨h1,h2,h3,h4,h5,
    HybridMSModeSeriesRepair.triangular_mode_leakage_summable ω (125*(d : ℝ)) δ hω hmono hC hδ hδ' hc⟩

#print axioms coordinate_le_frequency
#print axioms frequency_one_le
#print axioms actual_torus_cubic_prefix
#print axioms actual_torus_uv_series
end LQG.Phenomenology.HybridMSTorusLatticeRepair
