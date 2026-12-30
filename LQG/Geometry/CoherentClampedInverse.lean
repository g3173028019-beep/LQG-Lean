import LQG.Geometry.CoherentLowVolumeTail

namespace LQG.Geometry.CoherentClampedInverse
noncomputable section
open Matrix Finset Complex Filter
open scoped Topology MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.CoherentAreaScale (normalized)
open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.CoherentScaledBianchiVolume
open LQG.Geometry.CoherentLowVolumeTail (centered_cfc energy_nonneg)
open LQG.Geometry.CFCGeometryEnergy

def clamp (δ x:ℝ) : ℝ := (max δ x)⁻¹

theorem clamp_cont (δ:ℝ) (hδ:0<δ) : Continuous (clamp δ) := (continuous_const.max continuous_id).inv₀ (fun x=>ne_of_gt (hδ.trans_le (le_max_left δ x)))

theorem clamp_bound (δ c x:ℝ) (hδ:0<δ) (hc:δ≤c) : (clamp δ x-c⁻¹)^2≤((δ*c)^2)⁻¹*(x-c)^2 := by
  let z:=max δ x
  have hz:δ≤z := le_max_left _ _
  have hzpos:0<z := hδ.trans_le hz
  have hcpos:0<c := hδ.trans_le hc
  have hs:(z-c)^2≤(x-c)^2 := by
    unfold z
    by_cases hx:δ≤x
    · rw [max_eq_right hx]
    · rw [max_eq_left (le_of_not_ge hx)]
      have h:=mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx)) (show 0≤2*c-δ-x by linarith)
      nlinarith only [h]
  have hd:(δ*c)^2≤(z*c)^2 := pow_le_pow_left₀ (mul_nonneg hδ.le hcpos.le) (mul_le_mul_of_nonneg_right hz hcpos.le) 2
  have he:(clamp δ x-c⁻¹)^2=(z-c)^2/(z*c)^2 := by
    change (z⁻¹-c⁻¹)^2=_
    field_simp [hzpos.ne',hcpos.ne'] <;> ring
  rw [he,mul_comm (((δ*c)^2)⁻¹) ((x-c)^2),←div_eq_mul_inv]
  exact div_le_div₀ (sq_nonneg _) hs (pow_pos (mul_pos hδ hcpos) 2) hd

variable {m:Type} [Fintype m] [DecidableEq m]

theorem clamp_centered_cfc (A:Mat m) (hA:A.IsHermitian) (δ c:ℝ) (hδ:0<δ) (v:m→ℂ) : hA.cfc (fun x=>clamp δ x-c⁻¹)*ᵥv=cfc (clamp δ) A*ᵥv-((c⁻¹:ℝ):ℂ) •v := by
  rw [←hA.cfc_eq,cfc_sub _ _ A (clamp_cont δ hδ).continuousOn continuousOn_const,cfc_const _ A hA.isSelfAdjoint,Algebra.algebraMap_eq_smul_one,sub_mulVec,smul_mulVec,one_mulVec]
  rfl

theorem clamp_error_bound (A:Mat m) (hA:A.IsHermitian) (δ c:ℝ) (hδ:0<δ) (hc:δ≤c) (v:m→ℂ) :
    energy (cfc (clamp δ) A*ᵥv-((c⁻¹:ℝ):ℂ) •v)≤((δ*c)^2)⁻¹*energy (A*ᵥv-(c:ℂ) •v) := by
  rw [←clamp_centered_cfc A hA δ c hδ v,←centered_cfc A hA c v,spectral_energy,spectral_energy,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (clamp_bound δ c _ hδ hc) (normSq_nonneg _)

theorem clamp_energy_bound (A:Mat m) (hA:A.IsHermitian) (δ:ℝ) (hδ:0<δ) (v:m→ℂ) : energy (cfc (clamp δ) A*ᵥv)≤(δ⁻¹)^2*energy v := by
  have hv : hA.cfc (fun _:ℝ=>1)*ᵥv=v := by rw [←hA.cfc_eq,cfc_const 1 A hA.isSelfAdjoint,Algebra.algebraMap_eq_smul_one,one_smul,one_mulVec]
  have he:=spectral_energy A hA (fun _:ℝ=>1) v
  rw [hv] at he
  rw [hA.cfc_eq,spectral_energy,he,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  simp only [one_pow,one_mul]
  have h1:0≤clamp δ (hA.eigenvalues i) := inv_nonneg.mpr (hδ.le.trans (le_max_left _ _))
  have h2:clamp δ (hA.eigenvalues i)≤δ⁻¹ := by
    unfold clamp
    simpa only [one_div] using div_le_div₀ (by norm_num:(0:ℝ)≤1) (le_refl (1:ℝ)) hδ (le_max_left δ (hA.eigenvalues i))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 2) (normSq_nonneg _)

def regulatedInverse (κ δ:ℝ) (n:ℕ) := cfc (clamp δ) (scaledVolume κ n)
def regulatedCentered (κ δ:ℝ) (n:ℕ) := regulatedInverse κ δ n*ᵥnormalized n-((classicalVolume κ)⁻¹:ℝ) •normalized n

theorem regulated_inverse_limit (κ δ:ℝ) (hκ:0≤κ) (hδ:0<δ) (hc:δ≤classicalVolume κ) : Tendsto (fun n:ℕ=>energy (regulatedCentered κ δ (n+2))) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>energy_nonneg _) (fun n=>clamp_error_bound _ (scaled_herm κ (n+2)) δ (classicalVolume κ) hδ hc _)
  change Tendsto (fun n:ℕ=>((δ*classicalVolume κ)^2)⁻¹*energy (volumeCentered κ (n+2))) atTop (𝓝 0)
  simpa only [mul_zero] using (volume_centered_limit κ hκ).const_mul ((δ*classicalVolume κ)^2)⁻¹

theorem regulated_uniform (κ δ:ℝ) (hδ:0<δ) (n:ℕ) (v:SpinBasis (pairedSpins n n)→ℂ) : energy (regulatedInverse κ δ n*ᵥv)≤(δ⁻¹)^2*energy v := clamp_energy_bound _ (scaled_herm κ n) δ hδ v

#print axioms regulated_inverse_limit
#print axioms regulated_uniform
end
end LQG.Geometry.CoherentClampedInverse
