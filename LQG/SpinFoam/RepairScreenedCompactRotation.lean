import LQG.SpinFoam.RepairActualCompactRotation
import LQG.SpinFoam.RepairScreenedEnergy
namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure
open LQG.SpinFoam.LightlikePort LQG.SpinFoam.Edge
open scoped InnerProductSpace Matrix ComplexConjugate
noncomputable section

lemma unitary_sum_normsq {ι:Type*}[Fintype ι][DecidableEq ι]
    (A:Matrix ι ι ℂ)(h:Aᴴ*A=1)(x:ι→ℂ):
    (∑i,‖(A*ᵥx) i‖^2)=∑i,‖x i‖^2:=by
  simp_rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self]
  change star (A*ᵥx) ⬝ᵥ (A*ᵥx)=star x ⬝ᵥ x
  rw [star_mulVec, dotProduct_mulVec,vecMul_vecMul,h,vecMul_one]

lemma D_transpose_energy (l:ℕ)(U:SU2)(x:I l→ℂ):
    (∑j:I l,‖∑i:I l,D l U i j*x i‖^2)=∑i:I l,‖x i‖^2:=by
  have hu : D l U * (D l U)ᴴ=1 :=
    Matrix.mem_unitaryGroup_iff.mp (Lightlike.SU2.spinRep l U).property
  have ht : ((D l U)ᵀ)ᴴ*(D l U)ᵀ=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one,Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose] using
      congrArg Matrix.transpose hu
  exact unitary_sum_normsq _ ht x

lemma actual_rotate_higher(n k:ℕ)(p:ℝ)(U:SU2)(i:I (n+2*k)):
    principalSeries (n:ℤ) p (mirrorFrame (embed U)) (higherState n k p i)=
      ∑ j:I (n+2*k),star (D (n+2*k) U j i) • higherState n k p j:=by
  apply (planeToCompact n p).injective
  rw [actual_compact_rotation_bridge,map_sum]
  simp_rw [map_smul,higherState,actual_selected_transport]
  exact actual_left_row_matrix U (n+2*k) i ⟨k,by omega⟩

lemma actual_rotate_minimal(n:ℕ)(γ:ℝ)(U:SU2)(i:MagIx n):
    screenU n γ (embed U) (minimalMagnetic n (γ*((n:ℝ)/2)) i)=
      ∑ j:MagIx n,star (D n U j i) • minimalMagnetic n (γ*((n:ℝ)/2)) j:=by
  simpa [screenU,actual_higherState_base] using actual_rotate_higher n 0 (γ*((n:ℝ)/2)) U i

/-- Actual right K-invariance of the original lowest projector energy
on every principal plane L² test vector. -/
theorem actual_screenEnergy_rightK(n:ℕ)(γ:ℝ)(G:Frame)(U:SU2)(v:L2C):
    screenEnergy n γ (G*embed U) v=screenEnergy n γ G v:=by
  unfold screenEnergy
  have h (i:MagIx n):
    translatedMagnetic n γ (G*embed U) i=
      ∑ j:MagIx n,star (D n U j i) • translatedMagnetic n γ G j:=by
    change screenU n γ (G*embed U) (minimalMagnetic n (γ*((n:ℝ)/2)) i)=_
    rw [screenU_mul,actual_rotate_minimal,map_sum]
    simp_rw [map_smul]
    rfl
  have hi (i:MagIx n) : ⟪translatedMagnetic n γ (G*embed U) i,v⟫_ℂ =
      ∑ j:MagIx n,D n U j i*⟪translatedMagnetic n γ G j,v⟫_ℂ := by
    rw [h,sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left]
    change star (star (D n U j i))*_ = _
    rw [star_star]
  simp only [hi]
  exact D_transpose_energy n U (fun i=>⟪translatedMagnetic n γ G i,v⟫_ℂ)

#print axioms actual_screenEnergy_rightK
#print axioms actual_rotate_higher
end
end LQG.SpinFoam.Magnetic
