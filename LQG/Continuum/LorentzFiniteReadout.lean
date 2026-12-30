import LQG.SpinFoam.PolarizationSchur
import LQG.SpinFoam.VariableFrameDensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
/-! Finite magnetic tomography by fixed coherent CP¹ rays. These readouts
avoid assuming that any particular KAK selection is jointly measurable. -/
noncomputable section
open Complex Finset MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.BoostRadial
open LQG.SpinFoam.Magnetic LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.Laplace LQG.Kinematics
def beam (n:ℕ)(u:rotations)(i:pairIx n):ℂ:=probePair n i u
theorem readout_exists (n:ℕ)(i:pairIx n):
 ∃b:rotations→₀ℂ,∀j,∑u∈b.support,b u*probePair n j u=if j=i then 1 else 0:=by
  classical
  let S:=Submodule.span ℂ (Set.range (beam n))
  let w:=((n:ℂ)+1)^2
  let W(u:rotations):pairIx n→ℂ:=(w*conj (probePair n i u)) • beam n u
  have C:Continuous W:=(continuous_const.mul (Complex.continuous_conj.comp (probe_cont n i))).smul (continuous_pi (fun j=>probe_cont n j))
  have I:Integrable W rotationMeasure:=C.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H:(∫u,W u ∂rotationMeasure)∈S:=by
    apply (S.restrictScalars ℝ).convex.integral_mem S.closed_of_finiteDimensional _ I
    exact Filter.Eventually.of_forall (fun u=>S.smul_mem _ (Submodule.subset_span (Set.mem_range_self u)))
  have U:(∫u,W u ∂rotationMeasure)=fun j=>if j=i then 1 else 0:=by
    funext j
    let Q:(pairIx n→ℂ) →L[ℂ] ℂ:=ContinuousLinearMap.proj j
    change Q (∫u,W u ∂rotationMeasure)=_
    rw [←Q.integral_comp_comm I]
    change (∫u,(w*conj (probePair n i u))*probePair n j u ∂rotationMeasure)=_
    have E(u:rotations):(w*conj (probePair n i u))*probePair n j u=w*(probePair n j u*conj (probePair n i u)):=by ring
    simp_rw [E];rw [integral_const_mul,probe_orthogonal]
    by_cases e:j=i
    · simp only [e,↓reduceIte];dsimp [w];field_simp [show (n:ℂ)+1≠0 by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)]
    · simp [e]
  rw [U] at H
  change _∈Submodule.span ℂ (Set.range (beam n)) at H
  rw [←Finsupp.range_linearCombination] at H
  obtain ⟨b,h⟩:=H;refine ⟨b,fun j=>?_⟩
  simpa [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,smul_eq_mul,beam] using congrFun h j
def readout (n:ℕ)(i:pairIx n):rotations→₀ℂ:=(readout_exists n i).choose
def extract (n:ℕ)(i:pairIx n)(F:rotations→ℂ):ℂ:=let b:=readout n i;∑u∈b.support,b u*F u
theorem extract_exact (n:ℕ)(i:pairIx n)(a:pairIx n→ℂ):extract n i (packet n a)=a i:=by
  classical
  let b:=readout n i
  have B:(∀j,∑u∈b.support,b u*probePair n j u=if j=i then 1 else 0):=(readout_exists n i).choose_spec
  unfold extract LQG.SpinFoam.Magnetic.packet;simp only [Finset.mul_sum];rw [Finset.sum_comm]
  calc _=∑j,a j*(∑u∈b.support,b u*probePair n j u):=by
         apply sum_congr rfl;intro j _;rw [Finset.mul_sum];apply sum_congr rfl;intro u _;ring
       _=_:=by simp_rw [B];simp
def measuredPacket (g:ℝ)(n:ℕ)(G:Frame)(u:rotations):ℂ:=
 physicalFace g n 1 G (ray u.1) (reverseRay (ray u.2))/(coherentPhase g*(Real.pi:ℂ))
theorem readout_meas (g:ℝ)(n:ℕ)(i:pairIx n):Measurable (fun G:Frame=>extract n i (measuredPacket g n G)):=by
  unfold extract
  apply Finset.measurable_sum;intro u _
  exact measurable_const.mul ((relative_kernel_meas g n _ _ (ray_unit u.1) (reverse_is_unit (ray_unit u.2))).div_const _)
#print axioms extract_exact
#print axioms readout_meas
end LQG.Continuum.BoostRadial
