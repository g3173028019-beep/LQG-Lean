import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Probability.ConditionalProbability
/-! A jointly invariant algebraic path law remains valid when
conditioning on an invariant event. If its normalized invariant law is
unique, the event has zero or full mass and every invariant observable
in a countably separated output is constant. Simultaneous invariance
under possibly uncountably many smearings is only ever used a map at
a time. -/
noncomputable section
namespace LQG.Kinematics.ConditionedFlux
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal
variable {X I : Type*} [MeasurableSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ] (r : I → X → X)
variable (mp : ∀ i, MeasurePreserving (r i) μ μ)
theorem restrict_invariant {B : Set X} (m : MeasurableSet B)
    (i : ∀ j, r j ⁻¹' B =ᵐ[μ] B) (j : I) :
    MeasurePreserving (r j) (μ.restrict B) (μ.restrict B) := by
  have q := (mp j).restrict_preimage m
  rwa [Measure.restrict_congr_set (i j)] at q
theorem zero_one (P : Measure X → Prop)
    (stable : ∀ (B : Set X), P ((μ B)⁻¹ • μ.restrict B))
    (uniq : ∀ ν : Measure X, IsProbabilityMeasure ν → P ν →
      (∀ j, MeasurePreserving (r j) ν ν) → ν = μ)
    {B : Set X} (m : MeasurableSet B) (i : ∀ j, r j ⁻¹' B =ᵐ[μ] B) :
    μ B = 0 ∨ μ Bᶜ = 0 := by
  by_cases z : μ B = 0
  · exact Or.inl z
  right
  let ν := (μ B)⁻¹ • μ.restrict B
  have one : IsProbabilityMeasure ν := cond_isProbabilityMeasure z
  have eq := uniq ν one (stable B) (fun j=>(restrict_invariant r mp m i j).smul_measure _)
  rw [←eq]
  change ((μ B)⁻¹ • μ.restrict B) Bᶜ = 0
  simp [Measure.restrict_apply m.compl]
theorem observable {Y : Type*} [MeasurableSpace Y] [Nonempty Y]
    [MeasurableSpace.CountablySeparated Y] (f : X → Y) (mf : Measurable f)
    (inv : ∀ i, f ∘ r i =ᵐ[μ] f)
    (zo : ∀ B : Set X, MeasurableSet B → (∀ j, r j ⁻¹' B =ᵐ[μ] B) → μ B = 0 ∨ μ Bᶜ = 0) :
    ∃ y, f =ᵐ[μ] Function.const X y := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro B hB
  have h (j : I) : r j ⁻¹' (f ⁻¹' B) =ᵐ[μ] (f ⁻¹' B) := by
    apply Eventually.set_eq
    filter_upwards [inv j] with a eq
    change f (r j a) ∈ B ↔ f a ∈ B
    rw [show f (r j a) = f a from eq]
  rcases zo _ (mf hB) h with z|z
  · right;apply ae_iff.mpr;simpa only [not_not] using z
  · left;exact ae_iff.mpr z
#print axioms zero_one
#print axioms observable
end LQG.Kinematics.ConditionedFlux
