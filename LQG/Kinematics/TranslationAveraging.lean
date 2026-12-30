import LQG.Kinematics.TranslationVacuum
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
/-! Weak versus strong spatial averaging in polygonal AL kinematics.
With any ordinary atomless probability law on the translation parameter,
the scalar matrix-coefficient average is exactly the vacuum projection.
The orbit of a non-vacuum vector is not even Bochner measurable. A
distributional sum over an algebraically distinct orbit is a different
operation; it must not be silently identified with this integral. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Wilson
open MeasureTheory TopologicalSpace
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

theorem coefficient_ae (μ:Measure ℝ) [NullSingletonClass μ] (u v:Hilbert) :
    (fun t=>inner ℂ (trans t u) v) =ᵐ[μ] fun _=>inner ℂ (vacuum (mean u)) v := by
  obtain ⟨B,c,h⟩ := coefficient_off_countable u v
  filter_upwards [c.ae_notMem μ] with t ht; rw [vacuum_inner,h t ht]

theorem averaged_coefficient (μ:Measure ℝ) [NullSingletonClass μ] [IsProbabilityMeasure μ] (u v:Hilbert) :
    (∫t, inner ℂ (trans t u) v ∂μ)=inner ℂ (vacuum (mean u)) v := by
  rw [integral_congr_ae (coefficient_ae μ u v)]; simp

private theorem weak_zero {T:Type*} [MeasurableSpace T] {μ:Measure T} {F:T→Hilbert}
    (h:AEStronglyMeasurable F μ) (zero:∀v:Hilbert,∀ᵐ t ∂μ,inner ℂ (F t) v=0) :
    ∀ᵐ t ∂μ,F t=0 := by
  obtain ⟨S,⟨C,count,cover⟩,mem⟩ := h.isSeparable_ae_range
  letI : Countable C := count.to_subtype
  have simultaneous : ∀ᵐ t ∂μ,∀c:C,inner ℂ (F t) c.val=0 := ae_all_iff.mpr (fun c=>zero c.val)
  filter_upwards [mem,simultaneous] with t hmem hc
  have closed : IsClosed {x:Hilbert | inner ℂ (F t) x=0} := isClosed_eq (by fun_prop) continuous_const
  have van : inner ℂ (F t) (F t)=0 :=
    closure_minimal (fun x hx=>hc ⟨x,hx⟩) closed (cover hmem)
  exact inner_self_eq_zero.mp van

theorem orbit_Bochner_iff_vacuum (μ:Measure ℝ) [NullSingletonClass μ] [NeZero μ] (u:Hilbert) :
    AEStronglyMeasurable (fun t=>trans t u) μ ↔ u=vacuum (mean u) := by
  constructor
  · intro hu
    let F := fun t=> trans t u - vacuum (mean u)
    have m : AEStronglyMeasurable F μ := hu.sub aestronglyMeasurable_const
    have weak (v:Hilbert) : ∀ᵐt ∂μ, inner ℂ (F t) v=0 := by
      filter_upwards [coefficient_ae μ u v] with t ht; change inner ℂ (trans t u-vacuum (mean u)) v=0
      rw [inner_sub_left,ht,sub_self]
    obtain ⟨t,ht⟩ := (weak_zero m weak).exists
    exact (trans t).injective ((sub_eq_zero.mp ht).trans (translation_fixed_vacuum t (mean u)).symm)
  · intro h
    have eq : (fun t=>trans t u)=(fun _:ℝ=>u) := by
      funext t; calc trans t u=trans t (vacuum (mean u)) := congrArg _ h
                     _ = u := (translation_fixed_vacuum t _).trans h.symm
    rw [eq]; exact aestronglyMeasurable_const

#print axioms averaged_coefficient
#print axioms orbit_Bochner_iff_vacuum
end LQG.Kinematics.Graph.PL.Wilson
