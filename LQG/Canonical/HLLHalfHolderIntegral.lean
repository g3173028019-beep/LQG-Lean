import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Exact split improper integral bound in the prior original HLL
gapless rectangular half-Hölder proof. For t^-1/2 times the operator
resolvent difference, use the low bound 2 x and high bound d/t.
The integration is over the full half-line, including arbitrarily
small singular-volume spectral values, with no spectral gap. -/
namespace LQG.Canonical.HLLHalfHolderIntegral
open MeasureTheory Set
open scoped Topology
noncomputable section
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem low_integral (r : ℝ) (hr : 0<r) :
    ∫ t : ℝ in Ioc 0 r, t^(-(1/2:ℝ)) = 2*Real.sqrt r := by
  rw [←intervalIntegral.integral_of_le hr.le,integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.sqrt_eq_rpow]
  ring

theorem high_integral (r : ℝ) (hr : 0<r) :
    ∫ t : ℝ in Ioi r, t^(-(3/2:ℝ)) = 2/Real.sqrt r := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ)< -1) hr]
  norm_num [Real.sqrt_eq_rpow,Real.rpow_neg (le_of_lt hr),div_eq_mul_inv]
  ring

theorem split_value (x d : ℝ) (hx : 0<x) (hd : 0<d) :
    4*x*Real.sqrt (d/x)+2*d/Real.sqrt (d/x)=6*Real.sqrt (x*d) := by
  rw [Real.sqrt_div hd.le,Real.sqrt_mul hx.le]
  have hA : Real.sqrt x ≠0 := (Real.sqrt_pos.2 hx).ne'
  have hB : Real.sqrt d ≠0 := (Real.sqrt_pos.2 hd).ne'
  field_simp [hA,hB]
  rw [Real.sq_sqrt hx.le,Real.sq_sqrt hd.le]
  ring

theorem split_majorant (f : ℝ→G) (hf : IntegrableOn f (Ioi (0:ℝ))) (x d : ℝ)
    (hx : 0<x) (hd : 0<d)
    (hlow : ∀ t>0, ‖f t‖≤2*x*t^(-(1/2:ℝ)))
    (hhigh : ∀ t>0, ‖f t‖≤d*t^(-(3/2:ℝ))) :
    ‖∫ t in Ioi (0:ℝ), f t‖ ≤ 6*Real.sqrt (x*d) := by
  let r := d/x
  have hr : 0<r := div_pos hd hx
  have h₁ : IntegrableOn f (Ioc 0 r) := hf.mono_set (fun t ht => ht.1)
  have h₂ : IntegrableOn f (Ioi r) := hf.mono_set (Ioi_subset_Ioi hr.le)
  have hlowInt : IntegrableOn (fun t : ℝ => t^(-(1/2:ℝ))) (Ioc 0 r) :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=r) (by norm_num : -1< -(1/2:ℝ))).1
  have hhighInt : IntegrableOn (fun t : ℝ => t^(-(3/2:ℝ))) (Ioi r) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hr
  have hL : ‖∫ t in Ioc 0 r, f t‖ ≤ ∫ t in Ioc 0 r, 2*x*t^(-(1/2:ℝ)) := by
    apply norm_integral_le_of_norm_le (hlowInt.const_mul (2*x))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hlow t ht.1
  have hH : ‖∫ t in Ioi r, f t‖ ≤ ∫ t in Ioi r, d*t^(-(3/2:ℝ)) := by
    apply norm_integral_le_of_norm_le (hhighInt.const_mul d)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hhigh t (hr.trans ht)
  have hu : Ioc (0:ℝ) r ∪ Ioi r=Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h); exact h.1; exact hr.trans h
    · intro h
      by_cases htr:t≤r
      · exact Or.inl ⟨h,htr⟩
      · exact Or.inr (lt_of_not_ge htr)
  have hdis : Disjoint (Ioc (0:ℝ) r) (Ioi r) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    exact (not_lt_of_ge ht.2) ht'
  rw [←hu,setIntegral_union hdis measurableSet_Ioi h₁ h₂]
  calc
    _ ≤ ‖∫ t in Ioc 0 r,f t‖+‖∫ t in Ioi r,f t‖ := norm_add_le _ _
    _ ≤ (∫ t in Ioc 0 r,2*x*t^(-(1/2:ℝ)))+(∫ t in Ioi r,d*t^(-(3/2:ℝ))) :=
      add_le_add hL hH
    _ = 6*Real.sqrt (x*d) := by
      rw [integral_const_mul,integral_const_mul,low_integral r hr,high_integral r hr]
      calc
        _ = 4*x*Real.sqrt r+2*d/Real.sqrt r := by ring
        _ = _ := split_value x d hx hd

#print axioms low_integral
#print axioms high_integral
#print axioms split_majorant
end
end LQG.Canonical.HLLHalfHolderIntegral
