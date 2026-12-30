import LQG.Geometry.CoherentScaledBianchiVolume

namespace LQG.Geometry.CoherentLowVolumeTail
noncomputable section
open Matrix Finset Complex Filter
open scoped Topology MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ALGauss
open LQG.Geometry.CoherentAreaScale (normalized)
open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.CoherentScaledBianchiVolume
open LQG.Geometry.CFCGeometryEnergy

def cutoff (δ x:ℝ) : ℝ := if x≤δ then 1 else 0

theorem scalar_tail (δ c x:ℝ) (hc:δ<c) : (cutoff δ x)^2≤((c-δ)^2)⁻¹*(x-c)^2 := by
  rw [mul_comm,←div_eq_mul_inv]
  by_cases hx:x≤δ
  · simp only [cutoff,if_pos hx,one_pow]
    apply (le_div_iff₀ (pow_pos (sub_pos.mpr hc) 2)).mpr
    have h : 0≤(δ-x)*(2*c-δ-x) := mul_nonneg (sub_nonneg.mpr hx) (by linarith)
    nlinarith only [h]
  · simp only [cutoff,if_neg hx,zero_pow (by decide:2≠0)]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)

variable {m:Type} [Fintype m] [DecidableEq m]

theorem centered_cfc (A:Mat m) (hA:A.IsHermitian) (c:ℝ) (v:m→ℂ) : hA.cfc (fun x=>x-c)*ᵥv=A*ᵥv-(c:ℂ) •v := by
  rw [←hA.cfc_eq,cfc_sub (fun x:ℝ=>x) (fun _=>c) A continuous_id.continuousOn continuousOn_const,
    cfc_id' ℝ A hA.isSelfAdjoint,cfc_const c A hA.isSelfAdjoint,Algebra.algebraMap_eq_smul_one,sub_mulVec,smul_mulVec,one_mulVec]
  rfl

theorem energy_nonneg (v:m→ℂ) : 0≤energy v := by
  have h:=dotProduct_star_self_nonneg v
  simpa [energy] using (Complex.le_def.mp h).1

theorem tail_energy_bound (A:Mat m) (hA:A.IsHermitian) (δ c:ℝ) (hc:δ<c) (v:m→ℂ) :
    energy (cfc (cutoff δ) A*ᵥv)≤((c-δ)^2)⁻¹*energy (A*ᵥv-(c:ℂ) •v) := by
  rw [hA.cfc_eq,←centered_cfc A hA c v,spectral_energy,spectral_energy,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (scalar_tail δ c (hA.eigenvalues k) hc) (normSq_nonneg _)

theorem cutoff_positive (A:Mat m) (δ:ℝ) : 0≤cfc (cutoff δ) A := cfc_nonneg (fun x _=>by unfold cutoff;split_ifs <;> norm_num)

theorem cutoff_idempotent (A:Mat m) (hA:A.IsHermitian) (δ:ℝ) : cfc (cutoff δ) A*cfc (cutoff δ) A=cfc (cutoff δ) A := by
  have h : (fun x:ℝ=>cutoff δ x*cutoff δ x)=cutoff δ := by funext x;unfold cutoff;split_ifs <;> norm_num
  have hs : (spectrum ℝ A).Finite := by rw [hA.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _
  rw [←cfc_mul (cutoff δ) (cutoff δ) A (hs.continuousOn _) (hs.continuousOn _),h]

def lowProjection (κ δ:ℝ) (n:ℕ) := cfc (cutoff δ) (scaledVolume κ n)
def lowMass (κ δ:ℝ) (n:ℕ) : ℝ := energy (lowProjection κ δ n*ᵥnormalized n)

theorem low_orthogonal (κ δ:ℝ) (n:ℕ) : (lowProjection κ δ n).IsHermitian ∧ lowProjection κ δ n*lowProjection κ δ n=lowProjection κ δ n :=
  ⟨(cutoff_positive _ _).posSemidef.isHermitian,cutoff_idempotent _ (scaled_herm κ n) _⟩

theorem low_gauss (κ δ:ℝ) (n:ℕ) (v:SpinBasis (pairedSpins n n)→ℂ) (hv:gauss (geomLegs (pairedSpins n n)) v) : gauss (geomLegs (pairedSpins n n)) (lowProjection κ δ n*ᵥv) := by
  intro a
  have h:Commute (lowProjection κ δ n) (∑i,geomLegs (pairedSpins n n) i a) := (scaled_commutes κ n a).cfc_real _
  rw [mulVec_mulVec,←h.eq,←mulVec_mulVec,hv a,mulVec_zero]

theorem low_mass_bound (κ δ:ℝ) (hδ:δ<classicalVolume κ) (n:ℕ) :
    lowMass κ δ n≤((classicalVolume κ-δ)^2)⁻¹*energy (volumeCentered κ n) := tail_energy_bound _ (scaled_herm κ n) _ _ hδ _

theorem low_mass_limit (κ:ℝ) (hκ:0≤κ) (δ:ℝ) (hδ:δ<classicalVolume κ) : Tendsto (fun n:ℕ=>lowMass κ δ (n+2)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>energy_nonneg _) (fun n=>low_mass_bound κ δ hδ _)
  simpa only [mul_zero] using (volume_centered_limit κ hκ).const_mul ((classicalVolume κ-δ)^2)⁻¹

theorem zero_volume_limit (κ:ℝ) (hκ:0<κ) : Tendsto (fun n:ℕ=>lowMass κ 0 (n+2)) atTop (𝓝 0) := low_mass_limit κ hκ.le 0 (classical_pos_volume κ hκ)

#print axioms low_orthogonal
#print axioms low_mass_bound
#print axioms zero_volume_limit
end
end LQG.Geometry.CoherentLowVolumeTail
