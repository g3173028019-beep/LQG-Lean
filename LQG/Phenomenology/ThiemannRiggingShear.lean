import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The zero-energy crossing is not a regular shell
Work in positive gravitational *energy* x=√(12πG) k; the constant change
dk=dx/√(12πG) cancels for a normalized kinematic preparation.
Use scalar Fourier momentum p≥0 and a finite triangular packet x+p≤B.
This calculation includes an actual bounded, finite-area preparation, not
a function constantly one throughout momentum space. -/
namespace LQG.Phenomenology.ThiemannRigging.Vertex
open Real Set MeasureTheory
open scoped Interval
noncomputable section

abbrev plane : Measure (ℝ×ℝ) := (volume:Measure ℝ).prod volume
def triangle(B:ℝ):Set (ℝ×ℝ):={z|0<z.1+z.2 ∧ z.1+z.2≤B ∧ 0≤z.1 ∧ 0≤z.2}
def tube(B:ℝ)(test:ℝ→ℝ)(t:ℝ):Set (ℝ×ℝ):=
  {z|z∈triangle B ∧ |z.2-z.1|*test (z.1+z.2)≤t}
def radius (test:ℝ→ℝ)(t v:ℝ):ℝ:=min v (t/test v)
def sliced(B:ℝ)(r:ℝ→ℝ):Set (ℝ×ℝ):=
  {z|z.1∈Ioc 0 B ∧ z.2∈Icc ((z.1-r z.1)/2) ((z.1+r z.1)/2)}
def shear(z:ℝ×ℝ):ℝ×ℝ:=(z.1+z.2,z.1)

theorem shear_preserves : MeasurePreserving shear plane plane :=by
  exact measurePreserving_swap.comp (measurePreserving_prod_add (volume:Measure ℝ) volume)

theorem slice_preimage(B t:ℝ)(test:ℝ→ℝ)(H:∀v:ℝ,0<v→0<test v):
    tube B test t=shear ⁻¹' sliced B (radius test t):=by
  ext ⟨x,p⟩
  change ((0<x+p ∧ x+p≤B ∧ 0≤x ∧ 0≤p) ∧ |p-x|*test (x+p)≤t) ↔
    ((0<x+p ∧ x+p≤B) ∧ ((x+p-radius test t (x+p))/2≤x ∧ x≤(x+p+radius test t (x+p))/2))
  by_cases h:0<x+p
  · have E:|p-x|≤radius test t (x+p) ↔ (0≤x ∧ 0≤p) ∧ |p-x|*test (x+p)≤t :=by
      rw [radius,le_min_iff,le_div_iff₀ (H _ h)]
      constructor
      · rintro ⟨A,C⟩;obtain ⟨a,b⟩:=abs_le.mp A;exact ⟨⟨by linarith,by linarith⟩,C⟩
      · rintro ⟨⟨a,b⟩,C⟩;exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,C⟩
    constructor
    · rintro ⟨⟨a,b,c,d⟩,e⟩
      obtain ⟨f,g⟩:=abs_le.mp (E.mpr ⟨⟨c,d⟩,e⟩)
      exact ⟨⟨a,b⟩,by linarith,by linarith⟩
    · rintro ⟨⟨a,b⟩,f,g⟩
      obtain ⟨⟨c,d⟩,e⟩:=E.mp (abs_le.mpr ⟨by linarith,by linarith⟩)
      exact ⟨⟨a,b,c,d⟩,e⟩
  · simp [h]

theorem sliced_measurable(B:ℝ){r:ℝ→ℝ}(R:Measurable r):MeasurableSet (sliced B r):=by
  exact (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_le ((measurable_fst.sub (R.comp measurable_fst)).div_const 2) measurable_snd).inter
    (measurableSet_le measurable_snd ((measurable_fst.add (R.comp measurable_fst)).div_const 2)))

theorem sliced_area {B:ℝ}{r:ℝ→ℝ}(R:Measurable r)(Bpos:0≤B)
    (C:∀v∈Ioc 0 B,0≤r v ∧ r v≤v):
    plane.real (sliced B r)=∫v in (0:ℝ)..B,r v:=by
  have Q : ∀v:ℝ,volume (Prod.mk v ⁻¹' sliced B r)=
      (Ioc (0:ℝ) B).indicator (fun v=>ENNReal.ofReal (r v)) v:=by
    intro v
    by_cases h:v∈Ioc (0:ℝ) B
    · have E:Prod.mk v ⁻¹' sliced B r=Icc ((v-r v)/2) ((v+r v)/2):=by ext x;simp [sliced,h]
      rw [E,Real.volume_Icc,indicator_of_mem h];congr 1;ring
    · have E:Prod.mk v ⁻¹' sliced B r=∅:=by ext x;simp [sliced,h]
      rw [E,measure_empty,indicator_of_notMem h];rfl
  have I:IntegrableOn r (Ioc 0 B):=by
    apply (integrableOn_const (C:=B) (s:=Ioc (0:ℝ) B) (by simp)).mono' R.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with v hv
    simpa only [Real.norm_of_nonneg (C _ hv).1] using (C _ hv).2.trans hv.2
  have pos:0≤ᵐ[volume.restrict (Ioc 0 B)] r:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with v hv
    exact (C _ hv).1
  rw [measureReal_def,plane,Measure.prod_apply (sliced_measurable B R)]
  simp_rw [Q]
  rw [lintegral_indicator measurableSet_Ioc,←ofReal_integral_eq_lintegral_ofReal I pos,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae pos),intervalIntegral.integral_of_le Bpos]

theorem actual_area (B t:ℝ)(test:ℝ→ℝ)(H:∀v:ℝ,0<v→0<test v)
    (T:Measurable test)(hB:0≤B)(ht:0≤t):
    plane.real (tube B test t)=∫v in (0:ℝ)..B,radius test t v:=by
  have R:Measurable (radius test t):=measurable_id.min (measurable_const.div T)
  rw [slice_preimage _ _ _ H,shear_preserves.measureReal_preimage (sliced_measurable _ R).nullMeasurableSet]
  apply sliced_area R hB;intro v hv
  exact ⟨le_min hv.1.le (div_nonneg ht (H _ hv.1).le),min_le_left _ _⟩

end
end LQG.Phenomenology.ThiemannRigging.Vertex
#print axioms LQG.Phenomenology.ThiemannRigging.Vertex.actual_area
