import LQG.Geometry.ZeroSpinLeg
import LQG.Geometry.VertexAreaGeneral
import LQG.Geometry.LengthReality

namespace LQG.Geometry.ZeroSpinAreaConsistency
noncomputable section
open Matrix Finset
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.ZeroSpinLeg
open LQG.Geometry.VertexAreaGeneral
open LQG.Geometry.GeneralGraspCasimir (cas dot)
open LQG.Geometry.PauliGrasp (Axis)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def extendSides (sides:ι→Side) (s₀:Side) : Option ι→Side := fun i=>match i with | none=>s₀ | some j=>sides j

theorem group_extension (n:ι→ℕ) (sides:ι→Side) (s₀ s:Side) (a:Axis) : group (addZero n) (extendSides sides s₀) s a=extendOp n (group n sides s a) := by
  unfold group
  rw [Finset.sum_filter,Finset.sum_filter,map_sum,Fintype.sum_option]
  have hnone : (if extendSides sides s₀ none=s then geomLegs (addZero n) none a else 0)=0 := by rw [none_flux];split_ifs <;> rfl
  rw [hnone,zero_add]
  apply sum_congr rfl
  intro i _
  change (if sides i=s then geomLegs (addZero n) (some i) a else 0)=extendOp n (if sides i=s then geomLegs n i a else 0)
  by_cases h:sides i=s <;> simp [h,some_flux]

theorem diff_extension (n:ι→ℕ) (sides:ι→Side) (s₀:Side) (a:Axis) : diff (addZero n) (extendSides sides s₀) a=extendOp n (diff n sides a) := by
  unfold diff U D
  rw [group_extension,group_extension,map_sub]

theorem rad_extension (n:ι→ℕ) (sides:ι→Side) (s₀:Side) : rad (addZero n) (extendSides sides s₀)=extendOp n (rad n sides) := by
  unfold rad cas dot
  simp only [diff_extension,map_add,map_mul]

theorem extend_cfc (n:ι→ℕ) (A:Mat (SpinBasis n)) (hA:A.IsHermitian) (f:ℝ→ℝ) : extendOp n (cfc f A)=cfc f (extendOp n A) := by
  let F : Mat (SpinBasis n) →⋆ₐ[ℝ] Mat (SpinBasis (addZero n)) := (extendOp n).toStarAlgHom
  have hF:Continuous F := F.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hFA:IsSelfAdjoint (F A) := by unfold IsSelfAdjoint;rw [←map_star,hA.isSelfAdjoint.star_eq]
  change F (cfc f A)=cfc f (F A)
  exact F.map_cfc f A (A.finite_real_spectrum.continuousOn f) hF hA.isSelfAdjoint hFA

theorem area_extension (κ:ℝ) (n:ι→ℕ) (sides:ι→Side) (s₀:Side) : area κ (addZero n) (extendSides sides s₀)=extendOp n (area κ n sides) := by
  unfold area
  rw [rad_extension,←extend_cfc n (rad n sides) (rad_hermitian n sides)]

theorem area_cylindrical (κ:ℝ) (n:ι→ℕ) (sides:ι→Side) (s₀:Side) (v:SpinBasis n→ℂ) : area κ (addZero n) (extendSides sides s₀)*ᵥextendVec n v=extendVec n (area κ n sides*ᵥv) := by rw [area_extension,extend_action]

#print axioms area_extension
#print axioms area_cylindrical
end
end LQG.Geometry.ZeroSpinAreaConsistency
