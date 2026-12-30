import LQG.SpinFoam.EdgeCharacterFusion
import LQG.SpinFoam.RepairPhysicalInvariantMarginal

/-! Actual SU2 character convolution and its physical coupled
Haar projection. The genuine representation coefficients and Schur
orthogonality are inherited; no weight-label permutation is treated
as a Clebsch isometry. -/
namespace LQG.SpinFoam.Edge
open Complex Matrix Finset MeasureTheory
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 280000
set_option maxRecDepth 10000
attribute [local irreducible] D

lemma actualD_inv (n:ℕ)(g:SU2):D n g⁻¹=(D n g)ᴴ:=by
  unfold D
  rw [map_inv]
  rfl

theorem actual_character_inv (n:ℕ)(g:SU2):character n g⁻¹=character n g := by
  unfold character
  rw [actualD_inv,Matrix.trace_conjTranspose]
  exact real_character _ _

lemma char_inverse_product (n:ℕ)(g u:SU2):
    character n (g⁻¹*u)=
      ∑i:Fin (n+1),∑j:Fin (n+1),conj (D n g j i)*D n u j i := by
  unfold character
  rw [Dmul,actualD_inv]
  simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]

theorem actual_character_convolution (m n:ℕ)(u:SU2):
    (∫g:SU2,character m g * character n (g⁻¹*u) ∂H)=
      if m=n then character n u/((n:ℂ)+1) else 0 := by
  let f(i:Fin (m+1))(j k:Fin (n+1))(g:SU2):ℂ:=
      (D m g i i*conj (D n g k j))*D n u k j
  have hc(i:Fin (m+1))(j k:Fin (n+1)):Continuous (f i j k):=
    (((Dc m).matrix_elem i i).mul (continuous_conj.comp ((Dc n).matrix_elem k j))).mul continuous_const
  have hi(i:Fin (m+1))(j k:Fin (n+1)):Integrable (f i j k) H:=
    (hc i j k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he(g:SU2):character m g*character n (g⁻¹*u)=∑i,∑j,∑k,f i j k g:=by
    rw [char_inverse_product,character,Matrix.trace]
    simp only [Matrix.diag_apply,Finset.sum_mul,Finset.mul_sum]
    calc
      _ = ∑ j:Fin (n+1),∑ i:Fin (m+1),∑ k:Fin (n+1),
          D m g i i*(conj (D n g k j)*D n u k j) := by
          exact sum_congr rfl (fun j _=>sum_comm)
      _ = ∑ i:Fin (m+1),∑ j:Fin (n+1),∑ k:Fin (n+1),
          D m g i i*(conj (D n g k j)*D n u k j) := sum_comm
      _ = _ := by
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro j _
        apply sum_congr rfl;intro k _
        unfold f;ring
  simp_rw [he]
  rw [integral_finsetSum univ (fun i _=>integrable_finsetSum univ
    (fun j _=>integrable_finsetSum univ (fun k _=>hi i j k)))]
  simp_rw [integral_finsetSum univ (fun j _=>integrable_finsetSum univ (fun k _=>hi _ j k)),
    integral_finsetSum univ (fun k _=>hi _ _ k)]
  have hf (i:Fin (m+1))(j k:Fin (n+1)):
      (∫g,f i j k g ∂H)=moment i i k j*D n u k j:=by
    unfold f moment
    rw [integral_mul_const]
    rfl
  simp_rw [hf]
  by_cases h:m=n
  · subst m
    simp only [if_true,schur_same,ite_mul,zero_mul]
    have hinner (i j:Fin (n+1)) : (∑k:Fin (n+1),
      (if i=k∧i=j then ((n:ℂ)+1)⁻¹ * D n u k j else 0)) =
        if i=j then ((n:ℂ)+1)⁻¹*D n u i j else 0 := by
      by_cases h:i=j
      · simp [h]
      · simp [h]
    simp_rw [hinner]
    simp only [sum_ite_eq,mem_univ,ite_true]
    rw [←mul_sum,mul_comm,←div_eq_mul_inv]
    rfl
  · simp [h,schur_distinct h]

#print axioms actual_character_convolution
end
end LQG.SpinFoam.Edge
