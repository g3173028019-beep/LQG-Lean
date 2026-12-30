import LQG.Geometry.CoherentAreaScale
import LQG.Geometry.AngleSpectral

namespace LQG.Geometry.CoherentAngleClosure
noncomputable section
open Matrix Finset Complex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.GeneralGraspCasimir
open LQG.Geometry.PhysicalGraspCasimir (geom_leg_casimir)
open LQG.Geometry.AngleMatrix
open LQG.Geometry.AngleSpectral (angle cosine_of_angle)
open LQG.Geometry.VertexAreaGeneral (closure_square)
open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.CoherentAreaScale (normalized_unit normalized_gauss)

abbrev spin (m:ℕ) := pairedSpins m m
abbrev B (m:ℕ) := SpinBasis (spin m)

theorem spin_eq (m:ℕ) (i:Fin 4) : spin m i=m := by fin_cases i <;> rfl

def D (m:ℕ) (i j:Fin 4) := dot (geomLegs (spin m) i) (geomLegs (spin m) j)

theorem dot_sum_gauss (m:ℕ) (v:B m→ℂ) (hv:gauss (geomLegs (spin m)) v) :
    (D m 0 1+D m 0 2+D m 0 3)*ᵥv= -((c m:ℂ) •v) := by
  let G:=geomLegs (spin m)
  have htot : cas (G 0)+(D m 0 1+D m 0 2+D m 0 3)=
      G 0 .x*(∑ k,G k .x)+G 0 .y*(∑ k,G k .y)+G 0 .z*(∑ k,G k .z) := by
    simp [D,G,cas,dot,Fin.sum_univ_four,mul_add] <;> abel
  have hG (a:Axis) : (∑ k,G k a)*ᵥv=0 := hv a
  have h : (cas (G 0)+(D m 0 1+D m 0 2+D m 0 3))*ᵥv=0 := by
    rw [htot]
    simp only [add_mulVec,←mulVec_mulVec,hG,mulVec_zero,zero_add]
  have hC : cas (G 0)*ᵥv=(c m:ℂ) •v := by
    change cas (geomLegs (spin m) 0)*ᵥv=_
    rw [geom_leg_casimir,←c_cast,spin_eq,smul_mulVec,one_mulVec]
  rw [add_mulVec,hC,add_comm,add_eq_zero_iff_eq_neg] at h
  exact h

theorem cosine_scaled (m:ℕ) (hm : 0 < m) (i j:Fin 4) :
    cosine (spin m) i j=((c m)⁻¹:ℝ) • D m i j := by
  have h : cosine (spin m) i j=
      ((((Real.sqrt (c (spin m i)))⁻¹:ℝ):ℂ)*(((Real.sqrt (c (spin m j)))⁻¹:ℝ):ℂ)) • D m i j :=
    dot_scaled _ _ _ _
  simp only [spin_eq] at h
  rw [←Complex.ofReal_mul,←pow_two,inv_pow,Real.sq_sqrt (c_pos m hm).le] at h
  exact h

theorem cosine_sum (m:ℕ) (hm : 0 < m) (v:B m→ℂ) (hv:gauss (geomLegs (spin m)) v) :
    (cosine (spin m) 0 1+cosine (spin m) 0 2+cosine (spin m) 0 3)*ᵥv= -v := by
  have hC (j:Fin 4) : cosine (spin m) 0 j=(((c m)⁻¹:ℝ):ℂ) • D m 0 j := cosine_scaled m hm 0 j
  rw [hC 1,hC 2,hC 3,←smul_add,←smul_add,smul_mulVec,dot_sum_gauss m v hv,
    smul_neg,smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ (c_pos m hm).ne',Complex.ofReal_one,one_smul]

theorem opposite_pair (m:ℕ) (v:B m→ℂ) (hv:gauss (geomLegs (spin m)) v) :
    D m 0 1*ᵥv=D m 2 3*ᵥv := by
  let G:=geomLegs (spin m)
  have h (a:Axis) : ((G 0 a+G 1 a)*(G 0 a+G 1 a))*ᵥv=((G 2 a+G 3 a)*(G 2 a+G 3 a))*ᵥv := by
    apply closure_square
    · have hh : G 0 a+G 1 a+(G 2 a+G 3 a)=∑ i,G i a := by rw [Fin.sum_univ_four];abel
      rw [hh];exact hv a
    · simp only [add_mul,mul_add,G]
      rw [legs_commute (spin m) 0 2 (by decide),legs_commute (spin m) 0 3 (by decide),
        legs_commute (spin m) 1 2 (by decide),legs_commute (spin m) 1 3 (by decide)]
      abel
  have H : pairCas (G 0) (G 1)*ᵥv=pairCas (G 2) (G 3)*ᵥv := by simp only [pairCas,cas,dot,add_mulVec,h]
  have hu (i:Fin 4) : cas (G i)=(c m:ℂ) •(1:Mat (B m)) := by
    change cas (geomLegs (spin m) i)=_
    rw [geom_leg_casimir,←c_cast,spin_eq]
  have hc01 (a:Axis) : G 0 a*G 1 a=G 1 a*G 0 a := legs_commute _ _ _ (by decide) _ _
  have hc23 (a:Axis) : G 2 a*G 3 a=G 3 a*G 2 a := legs_commute _ _ _ (by decide) _ _
  rw [pair_decompose _ _ hc01,pair_decompose _ _ hc23] at H
  simp only [hu,add_mulVec,smul_mulVec,one_mulVec] at H
  funext p
  have hh:=congrFun H p
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
  change (dot (G 0) (G 1)*ᵥv) p=(dot (G 2) (G 3)*ᵥv) p
  linear_combination (1/2:ℂ)*hh

theorem actual_cos_sum (m:ℕ) (hm : 0 < m) :
    (cfc Real.cos (angle (spin m) 0 1)+cfc Real.cos (angle (spin m) 0 2)+cfc Real.cos (angle (spin m) 0 3))*ᵥ
      LQG.Geometry.CoherentAreaScale.normalized m= -LQG.Geometry.CoherentAreaScale.normalized m := by
  have hp (i:Fin 4) : 0 < spin m i := by simpa only [spin_eq] using hm
  rw [cosine_of_angle _ 0 1 (by decide) (hp 0) (hp 1),cosine_of_angle _ 0 2 (by decide) (hp 0) (hp 2),cosine_of_angle _ 0 3 (by decide) (hp 0) (hp 3)]
  exact cosine_sum m hm _ (normalized_gauss m)

def meanCos (m:ℕ) (j:Fin 4) : ℝ :=
    (star (LQG.Geometry.CoherentAreaScale.normalized m) ⬝ᵥ (cfc Real.cos (angle (spin m) 0 j)*ᵥLQG.Geometry.CoherentAreaScale.normalized m)).re

theorem mean_cos_sum (m:ℕ) (hm : 0 < m) : meanCos m 1+meanCos m 2+meanCos m 3= -1 := by
  let w:=LQG.Geometry.CoherentAreaScale.normalized m
  have h:=congrArg (fun v:B m→ℂ=>star w ⬝ᵥ v) (actual_cos_sum m hm)
  simp only [add_mulVec,dotProduct_add,dotProduct_neg,show star w ⬝ᵥw=1 from normalized_unit m] at h
  have hr:=congrArg Complex.re h
  simpa only [meanCos,w,Complex.add_re,Complex.neg_re,normalized_unit m,Complex.one_re] using hr

theorem nontrivial_mean_range (m:ℕ) (hm : 0 < m) :
    (meanCos m 1 ≤ -1/3 ∨ meanCos m 2 ≤ -1/3 ∨ meanCos m 3 ≤ -1/3) ∧
    (-1/3 ≤ meanCos m 1 ∨ -1/3 ≤ meanCos m 2 ∨ -1/3 ≤ meanCos m 3) := by
  have h:=mean_cos_sum m hm
  constructor <;> by_contra hh <;> push_neg at hh <;> linarith [hh.1,hh.2.1,hh.2.2]

#print axioms cosine_sum
#print axioms opposite_pair
#print axioms actual_cos_sum
#print axioms mean_cos_sum
#print axioms nontrivial_mean_range
end
end LQG.Geometry.CoherentAngleClosure
