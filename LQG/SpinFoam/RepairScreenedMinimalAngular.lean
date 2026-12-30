import LQG.SpinFoam.RepairActualGreenAngularSchur
import LQG.SpinFoam.RepairScreenedCompactRotation
namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure
open scoped InnerProductSpace ComplexConjugate Matrix
noncomputable section
set_option maxHeartbeats 400000

/-- The actual Haar angular average on a complete minimal multiplet
is precisely the norm of its coefficients times the lowest block
trace divided by dimension. -/
theorem screened_minimal_angular(n:ℕ)(c:I (n+2*0)→ℂ)(w:Hilbert):
    (∫ g:SU2, ‖⟪leftK g (∑ i, c i • state (typeColumn n 0 i)),w⟫_ℂ‖^2 ∂H)=
     (∑i,‖c i‖^2) *
       (∑i:I (n+2*0),‖⟪state (typeColumn n 0 i),w⟫_ℂ‖^2)/((n+1:ℕ):ℝ) := by
  let B (g:SU2)(i:I (n+2*0)) := ⟪leftK g (state (typeColumn n 0 i)),w⟫_ℂ
  have hB(i:I (n+2*0)):Continuous (fun g=>B g i) := by
    have e(g:SU2):B g i=∑ j:I (n+2*0),D (n+2*0) g j i*⟪state (typeColumn n 0 j),w⟫_ℂ:=by
      unfold B
      have hh : leftK g (state (typeColumn n 0 i))=∑ j:I (n+2*0),star (D (n+2*0) g j i) • state (typeColumn n 0 j) := by
        exact actual_left_row_matrix g (n+2*0) i ⟨0,by omega⟩
      rw [hh,sum_inner]
      apply Finset.sum_congr rfl; intro j _
      rw [inner_smul_left]
      change star (star (D (n+2*0) g j i))*_=_
      rw [star_star]
    simp_rw [e]
    exact continuous_finsetSum _ (fun j _=>((Dc _).matrix_elem _ _).mul continuous_const)
  let X(g:SU2):ℂ:=∑i,star (c i)*B g i
  have hX(g:SU2):⟪leftK g (∑ i, c i • state (typeColumn n 0 i)),w⟫_ℂ=X g:=by
    unfold X B
    rw [map_sum,sum_inner]
    apply Finset.sum_congr rfl;intro i _
    rw [map_smul,inner_smul_left]
    rfl
  have hXc : Continuous X:=continuous_finsetSum _ (fun i _=>continuous_const.mul (hB i))
  simp_rw [hX]
  have hcast:(↑(∫g:SU2,‖X g‖^2 ∂H):ℂ)=∫g:SU2, X g*star (X g) ∂H:=by
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with g
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    exact mul_comm _ _
  apply Complex.ofReal_injective
  rw [hcast]
  have he(g:SU2):X g*star (X g)=∑ i:I (n+2*0),∑ j:I (n+2*0),
      (star (c i)*c j)*(B g i*star (B g j)):=by
    unfold X
    rw [star_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    rw [star_mul,star_star]
    ring
  simp_rw [he]
  have hInt(i j:I (n+2*0)):Integrable (fun g:SU2=>(star (c i)*c j)*(B g i*star (B g j))) H:=
    (continuous_const.mul ((hB i).mul (hB j).star)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hInt i j))]
  simp_rw [integral_finsetSum _ (fun j _=>hInt _ j),integral_const_mul]
  have hp(i j:I (n+2*0)): (∫g:SU2,B g i*star (B g j) ∂H)=
      if i=j then
        (∑a:I (n+2*0),⟪state (typeColumn n 0 a),w⟫_ℂ*
          ⟪w,state (typeColumn n 0 a)⟫_ℂ)/((n+2*0:ℕ)+1:ℂ) else 0:=by
    have hh:=compact_angular_pair n 0 0 i j w
    have hk:typeColumn n 0 i=typeColumn n 0 j ↔ i=j:=by simp [typeColumn]
    simp only [hk] at hh
    convert hh using 1
    apply integral_congr_ae
    filter_upwards [] with g
    unfold B
    change _ * (starRingEnd ℂ) ⟪leftK g (state (typeColumn n 0 j)),w⟫_ℂ = _
    rw [inner_conj_symm]
  simp_rw [hp,mul_ite,mul_zero]
  simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  push_cast
  have hnorm (z:ℂ) : (↑‖z‖:ℂ)^2=star z*z := by
    rw [←Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    rfl
  simp_rw [hnorm]
  have hx(a:I (n+2*0)):⟪state (typeColumn n 0 a),w⟫_ℂ*⟪w,state (typeColumn n 0 a)⟫_ℂ=
     star (⟪state (typeColumn n 0 a),w⟫_ℂ)*⟪state (typeColumn n 0 a),w⟫_ℂ:=by
    have hh : star (⟪state (typeColumn n 0 a),w⟫_ℂ) = ⟪w,state (typeColumn n 0 a)⟫_ℂ := by
      exact inner_conj_symm _ _
    rw [hh]
    ring
  simp_rw [hx]
  try rw [←Finset.sum_mul]
  push_cast
  ring

#print axioms screened_minimal_angular
end
end LQG.SpinFoam.Magnetic
