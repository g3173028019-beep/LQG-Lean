import LQG.Canonical.ChangingSpinSectionLaw
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Set Finset Filter
open scoped Topology
def depthCut(n:ℕ):Finset Word:=(Finset.range (n+2)).biUnion layer
theorem cut_depth(p:Word)(n:ℕ):p∈depthCut n ↔ p.length<n+2:=by simp [depthCut,Finset.mem_biUnion,mem_layer]
theorem depth_cofinal:Tendsto depthCut atTop atTop:=by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro i j ij p hp;exact (cut_depth p j).mpr (by have :=(cut_depth p i).mp hp;omega)
  · intro p;exact ⟨p.length,(cut_depth ..).mpr (by omega)⟩
def depthLaw(g:ℝ)(n:ℕ):ProbabilityMeasure ℝ:=sectionLaw g (depthCut n) ((cut_depth [] n).mpr (by simp))
theorem depth_second(g:ℝ)(n:ℕ):(∫t,t^2 ∂(depthLaw g n:Measure ℝ))=(d g)^2+1/8:=by
  apply section_second <;>rw [cut_depth] <;>simp <;>omega
theorem tight_depth(g:ℝ):IsTightMeasureSet {((μ:ProbabilityMeasure ℝ):Measure ℝ)| μ∈Set.range (depthLaw g)}:=by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le];intro ε hε
  by_cases top:ε=⊤
  · exact ⟨∅,isCompact_empty,fun _ _=>top ▸ le_top⟩
  let M:ℝ:=(d g)^2+1/8;let a:=ε.toReal;let R:=1+M/a
  have ha:0<a:=ENNReal.toReal_pos hε.ne' top
  have hM:0≤M:=by dsimp [M];positivity
  have ge:1≤R:=by dsimp [R];linarith only [div_nonneg hM ha.le]
  have hR:0<R:=lt_of_lt_of_le (by norm_num) ge
  refine ⟨Icc (-R) R,isCompact_Icc,?_⟩;rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  let μ:Measure ℝ:=depthLaw g n
  have sub:(Icc (-R) R)ᶜ⊆{x:ℝ|R≤x^2}:=by
    intro x hx;change ¬(-R≤x ∧ x≤R) at hx;change R≤x^2
    by_cases l:-R≤x
    · have u:R<x:=lt_of_not_ge (fun h=>hx ⟨l,h⟩);nlinarith only [u,ge,mul_nonneg (show 0≤x-1 by linarith) (show 0≤x by linarith)]
    · have u:x< -R:=lt_of_not_ge l;nlinarith only [u,ge,mul_nonneg (show 0≤-x-1 by linarith) (show 0≤-x by linarith)]
  have hi:Integrable (fun t:ℝ=>t^2) μ:=FiniteBorn.law_integrable (eigen g (depthCut n)) (levels g (depthCut n)) (bare (depthCut n) ((cut_depth [] n).mpr (by simp))) _
  have mark:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun t:ℝ=>t^2) (Eventually.of_forall fun t=>sq_nonneg t) hi R
  rw [show (∫t,t^2 ∂μ)=M from depth_second g n] at mark
  have k:R*μ.real (Icc (-R) R)ᶜ≤M:=(mul_le_mul_of_nonneg_left (measureReal_mono sub (by finiteness)) hR.le).trans mark
  have ma:M≤R*a:=by dsimp [R];rw [add_mul,one_mul,div_mul_cancel₀ _ ha.ne'];linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) top).mp
  exact (mul_le_mul_iff_right₀ hR).mp (k.trans ma)
theorem physical_limit_point(g:ℝ):∃μ:ProbabilityMeasure ℝ,∃k:ℕ→ℕ,StrictMono k ∧ Tendsto (fun n=>depthLaw g (k n)) atTop (𝓝 μ):=by
  obtain ⟨μ,_,k,hk,h⟩:=(isCompact_closure_of_isTightMeasureSet (tight_depth g)).tendsto_subseq (x:=depthLaw g) (fun n=>subset_closure (Set.mem_range_self n));exact ⟨μ,k,hk,h⟩
#print axioms physical_limit_point
end
end LQG.Canonical.ChangingSpinTree
