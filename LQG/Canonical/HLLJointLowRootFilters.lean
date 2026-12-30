import LQG.Canonical.HLLOrderedUnitaryLimit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Exact operational low-root spectral bound from the earlier
physical-root approximation note, on the true common local root form
domain. No commutation of individual local roots or projections is
assumed; the proof telescopes in any specified order. -/
namespace LQG.Canonical.HLLJointLowRootFilters
open Set
open scoped InnerProductSpace LinearPMap
open LQG.Canonical.ReducedDustHilbertOperators LQG.Canonical.ReducedDustActualPositiveHamiltonian
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {V : Type*} [Fintype V]

/-- General spectral theorem consequence: for a positive selfadjoint
form factor R, the true spectral projection Q=1_(η,∞)(R²) has
complement contractive and η||Q x||²≤||R x||². This is the ordinary
spectral measure Markov inequality used in the original note. -/
structure LocalRootSpectralProjection (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  above : (H →ₗ.[ℂ] H) → ℝ → H →L[ℂ] H
  orthogonal_projection : ∀ R η, IsSelfAdjoint R → Positive R → 0<η →
    (above R η).adjoint=above R η ∧ (above R η).comp (above R η)=above R η
  complement_contract : ∀ R η, IsSelfAdjoint R → Positive R → 0<η →
    ∀ x, ‖x-above R η x‖≤‖x‖
  markov : ∀ R η, IsSelfAdjoint R → Positive R → 0<η →
    ∀ x : R.domain, η*‖above R η x.val‖^2≤‖R x‖^2

def rootEnergy (R : V→H→ₗ.[ℂ] H) (x : (stack R).domain) : ℝ :=
  ∑ v, ‖R v ⟨x.val,(mem_commonDomain R x.val).1 x.property v⟩‖^2

theorem local_event_sum (S : LocalRootSpectralProjection H) (R : V→H→ₗ.[ℂ] H)
    (hR : ∀ v, IsSelfAdjoint (R v) ∧ Positive (R v))
    (η E : ℝ) (hη : 0<η) (x : (stack R).domain) (hE : rootEnergy R x≤E) :
    (∑ v, ‖S.above (R v) η x.val‖^2) ≤ E/η := by
  apply (le_div_iff₀ hη).2
  rw [mul_comm,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun v _ => S.markov (R v) η (hR v).1 (hR v).2 hη
    ⟨x.val,(mem_commonDomain R x.val).1 x.property v⟩)).trans hE

def complement (Q : V→H→L[ℂ] H) (v : V) (x : H) : H := x-Q v x

def filterProduct (Q : V→H→L[ℂ] H) : List V → H → H
  | [], x => x
  | v::vs,x => complement Q v (filterProduct Q vs x)

/-- Actual ordered product error for arbitrary noncommuting
contractions with complements. -/
theorem telescope (Q : V→H→L[ℂ] H) (hQ : ∀ v x, ‖complement Q v x‖≤‖x‖)
    (x : H) (vs : List V) :
    ‖filterProduct Q vs x-x‖ ≤ (vs.map (fun v => ‖Q v x‖)).sum := by
  induction vs with
  | nil => simp [filterProduct]
  | cons v vs ih =>
    let y := filterProduct Q vs x
    change ‖complement Q v y-x‖≤‖Q v x‖ + (vs.map (fun v => ‖Q v x‖)).sum
    have he : complement Q v y-x = complement Q v (y-x) - Q v x := by
      simp [complement,map_sub]; abel
    rw [he]
    calc
      _ ≤ ‖complement Q v (y-x)‖+‖Q v x‖ := norm_sub_le _ _
      _ ≤ ‖y-x‖+‖Q v x‖ := add_le_add (hQ v (y-x)) le_rfl
      _ ≤ _ := by rw [add_comm]; exact add_le_add le_rfl ih

/-- The quantitative norm estimate for a definite actual ordering of
the finite vertices. An arbitrary order is represented equivalently
by a permutation of the vertex enumeration. -/
theorem physical_low_filter (S : LocalRootSpectralProjection H) (R : V→H→ₗ.[ℂ] H)
    (hR : ∀ v, IsSelfAdjoint (R v) ∧ Positive (R v))
    (η E : ℝ) (hη : 0<η) (x : (stack R).domain) (hE : rootEnergy R x≤E) :
    ‖filterProduct (fun v => S.above (R v) η) (Finset.univ : Finset V).toList x.val-x.val‖ ≤
      Real.sqrt ((Fintype.card V : ℝ)*E/η) := by
  classical
  have he := local_event_sum S R hR η E hη x hE
  have ht := telescope (fun v => S.above (R v) η)
    (fun v y => S.complement_contract _ _ (hR v).1 (hR v).2 hη y) x.val (Finset.univ : Finset V).toList
  have hsum : ((Finset.univ : Finset V).toList.map (fun v => ‖S.above (R v) η x.val‖)).sum =
      ∑ v,‖S.above (R v) η x.val‖ := by simp
  rw [hsum] at ht
  apply ht.trans
  apply Real.le_sqrt_of_sq_le
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ : V => (1 : ℝ)) (fun v => ‖S.above (R v) η x.val‖)
  calc
    _ ≤ (Fintype.card V : ℝ)*∑ v,‖S.above (R v) η x.val‖^2 := by simpa using hc
    _ ≤ (Fintype.card V : ℝ)*(E/η) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

#print axioms local_event_sum
#print axioms telescope
#print axioms physical_low_filter
end
end LQG.Canonical.HLLJointLowRootFilters
