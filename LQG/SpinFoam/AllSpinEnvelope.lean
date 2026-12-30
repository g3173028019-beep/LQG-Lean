import LQG.SpinFoam.DisjointSpinRate

/-! Five complementary disjoint pairs partition the 10 labeled triangle
representations exactly. Their noncompact estimates imply a simultaneous
mixed-spin product bound with inverse fifth powers of all dimensions. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Finset
noncomputable section

def pairTable : Fin 5→Face×Face :=![
  (⟨(0,1),by decide⟩,⟨(2,3),by decide⟩),
  (⟨(0,2),by decide⟩,⟨(3,4),by decide⟩),
  (⟨(0,3),by decide⟩,⟨(1,4),by decide⟩),
  (⟨(0,4),by decide⟩,⟨(1,2),by decide⟩),
  (⟨(1,3),by decide⟩,⟨(2,4),by decide⟩)]
private theorem table_apart (i:Fin 5):apart (pairTable i).1 (pairTable i).2:=by
  unfold apart;fin_cases i <;> decide

def faceOfSlot (p:Fin 5×Bool):Face:=if p.2 then (pairTable p.1).1 else (pairTable p.1).2
private theorem slots_bijective : Function.Bijective faceOfSlot :=by
  exact ⟨by decide,by decide⟩
private theorem table_prod (w:Face→ℝ):
   (∏i:Fin 5,w (pairTable i).1*w (pairTable i).2)=∏f:Face,w f:=by
  let E:Fin 5×Bool≃Face:=Equiv.ofBijective _ slots_bijective
  rw [←Fintype.prod_equiv E (fun p=>w (faceOfSlot p)) w (fun _=>rfl),Fintype.prod_prod_type]
  apply prod_congr rfl;intro i _;simp [faceOfSlot]

def allDim (D:Boundary):ℝ:=∏f:Face,((D.twoSpin f:ℝ)+1)
def universalConstant:ℝ:=16^8*16*radialVolume

theorem dim_pos (D:Boundary):0<allDim D:=prod_pos fun f _=>by positivity
theorem universal_pos :0≤universalConstant:=mul_nonneg (by positivity) radialVolume_nonneg
theorem mass_nonneg (γ:ℝ)(D:Boundary):0 ≤ mass γ D:=integral_nonneg fun _=>norm_nonneg _

theorem mixed_spin_fifth (γ:ℝ)(D:Boundary):
    (mass γ D)^5 * allDim D ≤ universalConstant^5:=by
  let w(f:Face):ℝ:=(D.twoSpin f:ℝ)+1
  have B(i:Fin 5):mass γ D * (w (pairTable i).1*w (pairTable i).2) ≤ universalConstant:=
    (le_div_iff₀ (by dsimp [w];positivity)).mp (matched_inverse_dimensions γ D (table_apart i))
  have H:=Finset.prod_le_prod₀ (s:=univ) (fun i _=>mul_nonneg (mass_nonneg γ D) (show 0 ≤ w (pairTable i).1*w (pairTable i).2 by dsimp [w];positivity)) (fun i _=>B i)
  rw [prod_mul_distrib,table_prod,prod_const,prod_const,card_univ,Fintype.card_fin] at H
  exact H

theorem mixed_spin_bound (γ:ℝ)(D:Boundary):
    mass γ D ≤ universalConstant/(allDim D)^((1:ℝ)/5):=by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (dim_pos D) _)).mpr
  apply (pow_le_pow_iff_left₀ (mul_nonneg (mass_nonneg _ _) (Real.rpow_nonneg (dim_pos _).le _)) universal_pos (by decide : (5:ℕ)≠0)).mp
  rw [mul_pow,←Real.rpow_natCast ((allDim D)^((1:ℝ)/5)) 5,←Real.rpow_mul (dim_pos _).le]
  norm_num
  exact mixed_spin_fifth γ D

theorem signed_bounded (γ:ℝ)(D:Boundary)(cross:ℕ):‖finiteVertex γ D cross‖ ≤ mass γ D:=by
  simp only [finiteVertex,vertexAmplitude,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,mass]
  exact norm_integral_le_integral_norm _

#print axioms mixed_spin_bound
#print axioms signed_bounded
end
end LQG.SpinFoam.Magnetic
