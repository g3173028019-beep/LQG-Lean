import LQG.Geometry.CoherentGraspPairTerm

namespace LQG.Geometry.CoherentFundamentalBounds
noncomputable section
open Matrix Finset Complex
open scoped ComplexConjugate
open LQG.Kinematics.Graph
open LQG.Kinematics.Graph.SpinDiff (half Two Cartesian)
open LQG.SpinFoam LQG.SpinFoam.Edge
open LQG.Geometry.CoherentTransition (transition)
open LQG.Geometry.CoherentGraspTransition (T O)
open LQG.Geometry.CoherentGraspPairTerm (U pairCoeff)
open LQG.Geometry.NondegenerateCoherentTetra (dirs)
open LQG.Geometry.SpinParity (index)
open LQG.Geometry.PauliGrasp (Axis)

theorem column_unit (g:SU2) (i:Fin 2) : ‖g.val i 0‖≤1 := by
  have h := ray_unit g
  change normSq (g.val 0 0)+normSq (g.val 1 0)=1 at h
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  fin_cases i
  · change ‖g.val 0 0‖^2 ≤ (1:ℝ)^2
    nlinarith only [h,sq_nonneg ‖g.val 1 0‖]
  · change ‖g.val 1 0‖^2 ≤ (1:ℝ)^2
    nlinarith only [h,sq_nonneg ‖g.val 0 0‖]

theorem half_entry (c:Cartesian) (i j:Fin 2) : ‖half c i j‖≤1 := by
  cases c <;> fin_cases i <;> fin_cases j <;> norm_num [half,norm_div,Complex.norm_I]

theorem product_entry {A B:Two} (hA:∀i j,‖A i j‖≤1) (hB:∀i j,‖B i j‖≤1) (i j:Fin 2) : ‖(A*B) i j‖≤2 := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  calc
    _ ≤ ‖A i 0*B 0 j‖+‖A i 1*B 1 j‖ := norm_add_le _ _
    _ ≤ 1*1+1*1 := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) (by norm_num)) (mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) (by norm_num))
    _ = _ := by norm_num

theorem transition_bound (u v:Fin 2→ℂ) (A:Two) (M:ℝ) (hM:0≤M)
    (hu:∀i,‖u i‖≤1) (hv:∀i,‖v i‖≤1) (hA:∀i j,‖A i j‖≤M) : ‖transition u v A‖≤4*M := by
  have hm (i:Fin 2) : ‖(A*ᵥv) i‖≤2*M := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    calc
      _ ≤ ‖A i 0*v 0‖+‖A i 1*v 1‖ := norm_add_le _ _
      _ ≤ M*1+M*1 := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul (hA _ _) (hv _) (norm_nonneg _) hM) (mul_le_mul (hA _ _) (hv _) (norm_nonneg _) hM)
      _ = _ := by ring
  unfold transition dotProduct
  rw [Fin.sum_univ_two]
  calc
    _ ≤ ‖star (u 0)*(A*ᵥv) 0‖+‖star (u 1)*(A*ᵥv) 1‖ := norm_add_le _ _
    _ ≤ 1*(2*M)+1*(2*M) := by
      simp only [norm_mul,norm_star]
      exact add_le_add (mul_le_mul (hu _) (hm _) (norm_nonneg _) (by norm_num)) (mul_le_mul (hu _) (hm _) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

theorem T_bound (g:SU2) (i:Fin 4) (a:Axis) : ‖T g i a‖≤4 := by
  simpa only [T,mul_one] using transition_bound _ _ (half (index a)) 1 (by norm_num) (column_unit (dirs i)) (column_unit (g*dirs i)) (half_entry (index a))

theorem U_bound (g:SU2) (i:Fin 4) (a b:Axis) : ‖U g i a b‖≤8 := by
  simpa only [U,show (4:ℝ)*2=8 by norm_num] using transition_bound _ _ (half (index a)*half (index b)) 2 (by norm_num) (column_unit (dirs i)) (column_unit (g*dirs i)) (product_entry (half_entry _) (half_entry _))

theorem O_bound (g:SU2) (i:Fin 4) : ‖O g i‖≤2 := by
  unfold O herm ray
  calc
    _ ≤ ‖conj ((dirs i).val 0 0)*(g*dirs i).val 0 0‖+‖conj ((dirs i).val 1 0)*(g*dirs i).val 1 0‖ := norm_add_le _ _
    _ ≤ 1*1+1*1 := by
      simp only [norm_mul,norm_conj]
      exact add_le_add (mul_le_mul (column_unit _ _) (column_unit _ _) (norm_nonneg _) (by norm_num)) (mul_le_mul (column_unit _ _) (column_unit _ _) (norm_nonneg _) (by norm_num))
    _ = _ := by norm_num

theorem pair_diff_bound (n:ℕ) (g:SU2) (i:Fin 4) (a b:Axis) :
    ‖pairCoeff n g i a b-T g i a*T g i b‖≤32/(n+2:ℝ) := by
  have h1 : ‖U g i a b*O g i‖≤16 := by rw [norm_mul];have h := mul_le_mul (U_bound g i a b) (O_bound g i) (norm_nonneg _) (by norm_num); norm_num at h; exact h
  have h2 : ‖T g i a*T g i b‖≤16 := by rw [norm_mul];have h := mul_le_mul (T_bound g i a) (T_bound g i b) (norm_nonneg _) (by norm_num); norm_num at h; exact h
  have h3 : ‖U g i a b*O g i-T g i a*T g i b‖≤32 := (norm_sub_le _ _).trans (by linarith only [h1,h2])
  have he : pairCoeff n g i a b-T g i a*T g i b=(U g i a b*O g i-T g i a*T g i b)/(n+2:ℂ) := by unfold pairCoeff;ring
  have hh : (n+2:ℂ)=((n+2:ℝ):ℂ) := by push_cast; rfl
  rw [he,norm_div,hh,Complex.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right h3 (by positivity)

theorem pair_norm_bound (n:ℕ) (g:SU2) (i:Fin 4) (a b:Axis) : ‖pairCoeff n g i a b‖≤48 := by
  have h2 : ‖T g i a*T g i b‖≤16 := by rw [norm_mul];have h := mul_le_mul (T_bound g i a) (T_bound g i b) (norm_nonneg _) (by norm_num); norm_num at h; exact h
  have h3 : 32/(n+2:ℝ)≤32 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [show (0:ℝ)≤n by positivity])
  have he : pairCoeff n g i a b=T g i a*T g i b+(pairCoeff n g i a b-T g i a*T g i b) := by ring
  calc
    _ = ‖T g i a*T g i b+(pairCoeff n g i a b-T g i a*T g i b)‖ := congrArg norm he
    _ ≤ ‖T g i a*T g i b‖+‖pairCoeff n g i a b-T g i a*T g i b‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [h2,pair_diff_bound n g i a b,h3]

#print axioms transition_bound
#print axioms pair_diff_bound
#print axioms pair_norm_bound
end
end LQG.Geometry.CoherentFundamentalBounds
