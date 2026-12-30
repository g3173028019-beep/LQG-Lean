import LQG.Kinematics.FluxInvariantMeasures
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
/-! Among *all* probability measures on polygonal transport coordinates
obeying composition (including singular candidates), invariance under
ordinary compactly supported smooth flux smearings characterizes AL.
Haar statistics are a theorem here, not an input. Not an assertion about
uniqueness of every abstract holonomy-flux Hilbert-space representation. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory MeasureTheory.Measure Spin Spin.PW
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem al_smooth : SmoothInvariant law := fun n h=>flux_haar n h.field

theorem same_chart_moment (ν:Measure (Segment→SU2)) [IsProbabilityMeasure ν] (joins:CollinearLaw ν)
    (inv:SmoothInvariant ν) (J:Finset Segment) (s:Atoms J→Label) :
    ∫a,(graphCoefficient _ s) ((canonicalGrid J).flat a) ∂ν =
    ∫a,(graphCoefficient _ s) ((canonicalGrid J).flat a) ∂law := by
  by_cases h:∀e,(s e).twiceJ=0
  · have one (a:Atoms J→SU2) : graphCoefficient _ s a=1 := by
      change (∏ e,coefficient (s e) (a e))=1; simp [scalar_spin_zero _ (h _)]
    simp [one]
  · push Not at h
    obtain ⟨i,ne⟩:=h
    rw [vanishing_moment ν joins inv s i ne,vanishing_moment law law_collinear al_smooth s i ne]

theorem flat_measure (ν:Measure (Segment→SU2)) [IsProbabilityMeasure ν] (joins:CollinearLaw ν)
    (inv:SmoothInvariant ν) (J:Finset Segment) : ν.map (canonicalGrid J).flat=law.map (canonicalGrid J).flat := by
  let m:=(canonicalGrid J).flat; let μ:=ν.map m; let η:=law.map m
  have meas:Measurable m := (finiteMP J).measurable
  letI : IsProbabilityMeasure μ:=(isProbabilityMeasure_map_iff meas.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure η:=(isProbabilityMeasure_map_iff meas.aemeasurable).mpr inferInstance
  let D:=expectation μ-expectation η
  have atoms : graphSpan (Atoms J)≤D.ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨s,rfl⟩
    change expectation μ _ -expectation η _=0
    rw [expect_eq,expect_eq]; apply sub_eq_zero.mpr
    change (∫x,graphCoefficient _ s x ∂ν.map m)=(∫x,graphCoefficient _ s x ∂law.map m)
    rw [integral_map meas.aemeasurable (graphCoefficient _ s).continuous.aestronglyMeasurable,
        integral_map meas.aemeasurable (graphCoefficient _ s).continuous.aestronglyMeasurable]
    exact same_chart_moment ν joins inv J s
  have every (f:C(Atoms J→SU2,ℂ)) : expectation μ f=expectation η f :=
    sub_eq_zero.mp (closure_minimal atoms D.isClosed_ker (graph_uniform_total _ f))
  change μ=η
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure; intro f
  let g:C(Atoms J→SU2,ℂ):=⟨fun x=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have eq:=every g
  rw [expect_eq,expect_eq] at eq
  change (∫x,(f x:ℂ) ∂μ)=(∫x,(f x:ℂ) ∂η) at eq
  rw [integral_complex_ofReal,integral_complex_ofReal] at eq
  exact_mod_cast eq

theorem unique_smooth_flux (ν:Measure (Segment→SU2)) [IsProbabilityMeasure ν] (joins:CollinearLaw ν) :
    SmoothInvariant ν ↔ ν=law := by
  constructor
  · intro inv; apply unique_polygonal; intro J
    have recEq : J.restrict =ᵐ[ν] sampling J ∘ (canonicalGrid J).flat := pointwise_reconstruct ν joins J
    rw [←(cylinders J).map_eq,Measure.map_congr recEq,Measure.map_congr (sampling_correct J),
      ←Measure.map_map (sampling_meas J) (finiteMP J).measurable,←Measure.map_map (sampling_meas J) (finiteMP J).measurable,
      flat_measure ν joins inv J]
  · rintro rfl; exact al_smooth

#print axioms flat_measure
#print axioms unique_smooth_flux
end LQG.Kinematics.Graph.PL.Surface
