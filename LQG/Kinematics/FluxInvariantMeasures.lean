import LQG.Kinematics.SmoothFluxSampling
import LQG.Kinematics.PunctureHaarMean
/-! Flux-invariant states need not initially have an L² density: on an
arbitrary probability measure obeying collinear composition, compact
smooth Weyl invariance annihilates every nontrivial magnetic chart moment.
No a-priori Haar marginal or absolute-continuity condition. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory MeasureTheory.Measure Spin Spin.PW
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def SmoothInvariant (ν:Measure (Segment→SU2)) :=
  ∀ n:Plane,∀h:SmoothSmear,MeasurePreserving (rotate n h.field) ν ν

def expectation {Y:Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ:Measure Y) [IsFiniteMeasure μ] : C(Y,ℂ)→L[ℂ]ℂ :=
  (L1.integralCLM' (α:=Y) (E:=ℂ) (μ:=μ) ℂ).comp (ContinuousMap.toLp 1 μ ℂ)
theorem expect_eq {Y:Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ:Measure Y) [IsFiniteMeasure μ] (f:C(Y,ℂ)) : expectation μ f=∫x,f x ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f)=_
  rw [←L1.integral_eq',L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p:=1) (𝕜:=ℂ) μ f)

theorem local_on_measure (ν:Measure (Segment→SU2)) (joinH:CollinearLaw ν) {J:Finset Segment}
    {i:Atoms J} {n:Plane} {p:Point} (pick:Isolates J i n p) (g:SU2) (h:SmoothSmear)
    (agrees:∀q∈active n J,h.field q=spike p g q) : ∀ᵐ a∂ν,
    (canonicalGrid J).flat (rotate n h.field a)=replaceOne i (g,readings n J a) := by
  have joints : ∀ᵐ a∂ν,∀j:Atoms J, a ((loc J j).1,hit n (loc J j).1 (loc J j).2)*
      a (hit n (loc J j).1 (loc J j).2,(loc J j).2)=a (loc J j) := by
    apply ae_all_iff.mpr; intro j
    exact joinH _ _ _ _ _ (left_mem_affineSpan_pair _ _ _) (hit_mem n _ _) (right_mem_affineSpan_pair _ _ _)
  filter_upwards [joints] with a along; funext j
  have act := agrees _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  change rotate n h.field a (loc J j)=_
  by_cases eq:j=i
  · subst j; rw [positive_crossing pick.left.le pick.right]
    simp only [replaceOne,Function.update_self,readings,act,spike,ite_eq_left pick.marked]; rfl
  · rw [replaceOne,Function.update_of_ne eq]
    change rotate n h.field a (loc J j)=a (loc J j)
    obtain side|miss:=pick.alone j eq
    · exact same_side side _ _
    · have value:h.field (hit n (loc J j).1 (loc J j).2)=1 := act.trans (ite_eq_right miss)
      by_cases l:0<n (loc J j).1 <;> by_cases r:0<n (loc J j).2 <;>
        simp [rotate,insert,value,l,r,along j]

theorem vanishing_moment (ν:Measure (Segment→SU2)) [IsProbabilityMeasure ν]
    (joinH:CollinearLaw ν) (inv:SmoothInvariant ν) {J:Finset Segment}
    (s:Atoms J→Label) (i:Atoms J) (pos:(s i).twiceJ≠0) :
    ∫a,(graphCoefficient _ s) ((canonicalGrid J).flat a) ∂ν=0 := by
  obtain ⟨n,p,pick⟩:=exists_isolating_plane J i
  let f:=graphCoefficient _ s
  let μ:=ν.map (readings n J)
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (readings_meas n J).aemeasurable).mpr inferInstance
  let T:=expectation μ
  have const (g:SU2) : T (currOne i f g)= ∫a,f ((canonicalGrid J).flat a) ∂ν := by
    obtain ⟨h,ha⟩:=interpolate (active n J) p g
    have m:=inv n h
    have ae:=local_on_measure ν joinH pick g h ha
    have mapped:=integral_map m.measurable.aemeasurable
      ((f.continuous.measurable.comp (finiteMP J).measurable).aestronglyMeasurable (μ:=ν.map (rotate n h.field)))
    rw [m.map_eq] at mapped
    simp only [Function.comp_apply] at mapped
    rw [show T=expectation μ from rfl,expect_eq]
    rw [show μ=ν.map (readings n J) from rfl,integral_map (readings_meas n J).aemeasurable
      (currOne i f g).continuous.aestronglyMeasurable,mapped]
    exact integral_congr_ae (ae.mono (fun a eq=>(congrArg f eq).symm))
  have sm:=T.integral_comp_comm (μ:=H) ((currOne i f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [const,integral_const] at sm
  rw [show H.real Set.univ=1 by simp,one_smul] at sm
  change _=T (∫g,currOne i (graphCoefficient _ s) g ∂H) at sm
  rwa [avg_one i s pos,map_zero] at sm

#print axioms local_on_measure
#print axioms vanishing_moment
end LQG.Kinematics.Graph.PL.Surface
