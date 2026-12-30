import LQG.Kinematics.TranslationIndependence
import Mathlib.Topology.Algebra.Module.Cardinality
/-! For vertical spatial translations the strongly continuous vectors in
polygonal AL kinematics are *exactly the constants*. For arbitrary L²
vectors, matrix coefficients factor at every parameter except a countable
set depending on the pair. This is a statement before diffeomorphism
averaging, including arbitrary non-cylindrical states. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Wilson
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def mean (v:Hilbert) : ℂ := ∫a,v a ∂law
def vacuum (c:ℂ) : Hilbert := Lp.const 2 law c

theorem vacuum_inner (c:ℂ) (v:Hilbert) : inner ℂ (vacuum c) v=mean v*star c := by
  rw [L2.inner_def,mean,←integral_mul_const]
  apply integral_congr_ae; filter_upwards [Lp.coeFn_const 2 law c] with x hx
  change inner ℂ (Lp.const 2 law c x) (v x)=v x*star c
  rw [hx,RCLike.inner_apply]; rfl

private theorem same_pull {f g:(Segment→SU2)→(Segment→SU2)} (m:MeasurePreserving f law law)
    (k:MeasurePreserving g law law) (v:Hilbert) (e:f=g) :
    Lp.compMeasurePreserving f m v=Lp.compMeasurePreserving g k v := by subst g; rfl
theorem trans_zero (v:Hilbert) : trans 0 v=v := by
  have eq : moved 0=id := by
    funext a s; change a (shiftZ 0 s.1,shiftZ 0 s.2)=a s
    have zero : shiftZ 0=AffineEquiv.refl ℝ Point := by
      have z : (![0,0,0]:Point)=0 := by ext i; fin_cases i <;> rfl
      rw [shiftZ,z,AffineEquiv.constVAdd_zero]
    rw [zero]; rfl
  exact (same_pull (affine_invariance _) (.id law) v eq).trans (Lp.compMeasurePreserving_id_apply v)

theorem translation_fixed_vacuum (s:ℝ) (c:ℂ) : trans s (vacuum c)=vacuum c := by
  apply Lp.ext
  let m := affine_invariance (shiftZ s)
  have p := Lp.coeFn_compMeasurePreserving (vacuum c) m
  have q := m.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 law c)
  filter_upwards [p,q,Lp.coeFn_const 2 law c] with x hp hq hr
  exact hp.trans (hq.trans hr.symm)

theorem coefficient_off_countable (u v:Hilbert) :
    ∃B:Set ℝ,B.Countable ∧ ∀t∉B,inner ℂ (trans t u) v=mean v*star (mean u) := by
  let f := fun a=>star (u a)
  have mf : Measurable f := (continuous_star.measurable.comp (Lp.stronglyMeasurable u).measurable)
  have mv := (Lp.stronglyMeasurable v).measurable
  obtain ⟨B,c,h⟩ := observable_independence f v mf mv
  refine ⟨B,c,?_⟩; intro t safe
  let p : MeasurePreserving (moved t) law law := affine_invariance (shiftZ t)
  let mp := mf.comp p.measurable
  have e := (h t safe).symm.integral_fun_mul_eq_mul_integral mv.aestronglyMeasurable mp.aestronglyMeasurable
  have mapint : (∫a,f (moved t a) ∂law)=∫a,f a ∂law := by
    have q := integral_map p.measurable.aemeasurable (mf.aestronglyMeasurable (μ:=law.map (moved t)))
    rw [p.map_eq] at q; exact q.symm
  have hc : (∫a,f a ∂law)=star (mean u) := integral_conj
  rw [L2.inner_def]
  calc _ = ∫a,v a*(f ∘ moved t) a ∂law := by
          apply integral_congr_ae; filter_upwards [Lp.coeFn_compMeasurePreserving u p] with x hx
          change inner ℂ (Lp.compMeasurePreserving _ p u x) (v x)=_
          rw [hx,RCLike.inner_apply]; rfl
    _ = mean v*(∫a,f (moved t a) ∂law) := e
    _ = _ := by rw [mapint,hc]

theorem continuous_iff_vacuum (u:Hilbert) :
    ContinuousAt (fun t=>trans t u) 0 ↔ u=vacuum (mean u) := by
  constructor
  · intro hu
    apply ext_inner_right ℂ; intro v
    obtain ⟨B,c,e⟩ := coefficient_off_countable u v
    let F := fun t=>inner ℂ (trans t u) v
    have hm : ContinuousAt F 0 := hu.inner continuousAt_const
    have inside : F 0 ∈ closure ({mean v*star (mean u)}:Set ℂ) :=
      hm.continuousWithinAt.mem_closure (c.dense_compl ℝ 0) (fun t ht=>e t ht)
    rw [closure_singleton] at inside
    change inner ℂ (trans 0 u) v=mean v*star (mean u) at inside
    rw [trans_zero] at inside; rwa [vacuum_inner]
  · intro h
    have he : (fun t=>trans t u)=(fun _:ℝ=>u) := by
      funext t; calc trans t u = trans t (vacuum (mean u)) := congrArg (trans t) h
                     _ = u := (translation_fixed_vacuum _ _).trans h.symm
    rw [he]; exact continuousAt_const

#print axioms coefficient_off_countable
#print axioms continuous_iff_vacuum
end LQG.Kinematics.Graph.PL.Wilson
