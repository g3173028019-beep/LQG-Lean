import LQG.Kinematics.GaussHilbert
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
/-! In an arbitrarily indexed product sigma-algebra one cannot silently
assume separability or equality with the Borel sigma-algebra of the full
product topology. Cylinder indicators are total in each finite-measure
L² space, by the pi-system theorem and uniqueness of set integrals. -/
noncomputable section
namespace LQG.Kinematics.Cyl
open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace
variable {I X : Type*} [MeasurableSpace X] (ν : Measure (I→X)) [IsFiniteMeasure ν]

theorem total_of_cylinders (K : Submodule ℂ (Lp ℂ 2 ν))
    (H : ∀ S (h:S∈measurableCylinders (fun _:I=>X)),
      indicatorConstLp 2 (MeasurableSet.of_mem_measurableCylinders h) (measure_ne_top ν S) (1:ℂ) ∈ K) :
    K.topologicalClosure=⊤ := by
  apply K.topologicalClosure_eq_top_iff.mpr; apply bot_unique
  intro v hv
  have iv : Integrable v ν := (Lp.memLp v).integrable (by norm_num)
  have base (S : Set (I→X)) (hS:S∈measurableCylinders (fun _:I=>X)) : ∫ x in S, v x ∂ν = 0 := by
    rw [← L2.inner_indicatorConstLp_one (MeasurableSet.of_mem_measurableCylinders hS) (measure_ne_top ν _) v]
    exact (K.mem_orthogonal v).mp hv _ (H S hS)
  have hu : ∫ x, v x ∂ν = 0 := by simpa using base Set.univ (univ_mem_measurableCylinders _)
  have all (U : Set (I→X)) (hU:MeasurableSet U) : ∫ x in U, v x ∂ν = 0 := by
    induction U,hU using MeasurableSpace.induction_on_inter
      (generateFrom_measurableCylinders (α:=fun _:I=>X)).symm (isPiSystem_measurableCylinders (α:=fun _:I=>X)) with
    | empty => simp
    | basic S hS => exact base S hS
    | compl S hm ih => rw [setIntegral_compl hm iv,hu,ih,sub_self]
    | iUnion sets hd hm ih => rw [integral_iUnion hm hd iv.integrableOn]; simp [ih]
  have hzero := MeasureTheory.Lp.ae_eq_zero_of_forall_setIntegral_eq_zero v (by simp) (fun _ _ _=>iv.integrableOn) (fun s hs _=>all s hs)
  change v = 0; exact Lp.eq_zero_iff_ae_eq_zero.mpr hzero

#print axioms total_of_cylinders
end LQG.Kinematics.Cyl
