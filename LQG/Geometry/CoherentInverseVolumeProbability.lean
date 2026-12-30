import LQG.Geometry.CoherentLowVolumeTail

namespace LQG.Geometry.CoherentInverseVolumeProbability
noncomputable section
open Matrix Finset Complex Filter
open scoped Topology MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.CoherentAreaScale (normalized)
open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.CoherentScaledBianchiVolume
open LQG.Geometry.CoherentLowVolumeTail (centered_cfc energy_nonneg)
open LQG.Geometry.CoherentPhysicalVolumeLimit (physicalScale)
open LQG.Geometry.BianchiLength (volume volume_nonneg inverse)
open LQG.Geometry.CFCGeometryEnergy

def radius (ε c:ℝ) := min (c/2) (ε*c^2/2)
def invBad (ε c y:ℝ) : ℝ := if ε≤|y-c⁻¹| then 1 else 0

theorem radius_pos (ε c:ℝ) (hε:0<ε) (hc:0<c) : 0<radius ε c := lt_min (by positivity) (by positivity)

theorem reciprocal_good (ε c x:ℝ) (hε:0<ε) (hc:0<c) (h:|x-c|<radius ε c) : |x⁻¹-c⁻¹|<ε := by
  have h1 : |x-c|<c/2 := h.trans_le (min_le_left _ _)
  have h2 : |x-c|<ε*c^2/2 := h.trans_le (min_le_right _ _)
  have hx:c/2<x := by have hh := (abs_lt.mp h1).1;linarith
  have hxpos : 0<x := by linarith
  have he : x⁻¹-c⁻¹=(c-x)/(x*c) := by field_simp [hxpos.ne',hc.ne'] <;> ring
  rw [he,abs_div,abs_of_pos (mul_pos hxpos hc),abs_sub_comm]
  apply (div_lt_iff₀ (mul_pos hxpos hc)).mpr
  have hm:=mul_lt_mul_of_pos_left hx (mul_pos hε hc)
  nlinarith only [h2,hm]

theorem inverse_bad_bound (ε c x:ℝ) (hε:0<ε) (hc:0<c) :
    (invBad ε c (x⁻¹))^2≤((radius ε c)^2)⁻¹*(x-c)^2 := by
  by_cases h:ε≤|x⁻¹-c⁻¹|
  · have hr:radius ε c≤|x-c| := le_of_not_gt (fun hh=>not_le_of_gt (reciprocal_good ε c x hε hc hh) h)
    have hs:=pow_le_pow_left₀ (radius_pos ε c hε hc).le hr 2
    rw [sq_abs] at hs
    simp only [invBad,if_pos h,one_pow]
    rw [mul_comm,←div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (radius_pos ε c hε hc) 2)).mpr (by simpa only [one_mul] using hs)
  · simp only [invBad,if_neg h,zero_pow (by decide:2≠0)]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)

def scaledInverse (κ:ℝ) (n:ℕ) : Mat (SpinBasis (pairedSpins n n)) := cfc (fun x:ℝ=>x⁻¹) (scaledVolume κ n)

theorem inverse_scaling (κ:ℝ) (n:ℕ) : scaledInverse κ n=(physicalScale n)⁻¹ •inverse κ (pairedSpins n n) := by
  let A:=volume κ (pairedSpins n n)
  have hA:A.IsHermitian := (volume_nonneg κ _).posSemidef.isHermitian
  have hs:(spectrum ℝ A).Finite := by rw [hA.spectrum_real_eq_range_eigenvalues];exact Set.finite_range _
  change cfc (fun x:ℝ=>x⁻¹) (physicalScale n •A)= (physicalScale n)⁻¹ •cfc (fun x:ℝ=>x⁻¹) A
  rw [←cfc_comp_const_mul (physicalScale n) (fun x:ℝ=>x⁻¹) A ((hs.image (fun x=>physicalScale n*x)).continuousOn _) hA.isSelfAdjoint]
  have h : (fun x:ℝ=>(physicalScale n*x)⁻¹)=fun x=> (physicalScale n)⁻¹*x⁻¹ := by
    funext x
    by_cases hp:physicalScale n=0
    · simp [hp]
    · by_cases hx:x=0
      · simp [hx]
      · field_simp [hp,hx] <;> ring
  rw [h,cfc_const_mul _ _ A (hs.continuousOn _)]

def badProjection (κ ε:ℝ) (n:ℕ) := cfc (invBad ε (classicalVolume κ)) (scaledInverse κ n)
def badMass (κ ε:ℝ) (n:ℕ) : ℝ := energy (badProjection κ ε n*ᵥnormalized n)

theorem bad_rewrite (κ ε:ℝ) (n:ℕ) : badProjection κ ε n=cfc (fun x:ℝ=>invBad ε (classicalVolume κ) (x⁻¹)) (scaledVolume κ n) := by
  unfold badProjection scaledInverse
  let A:=scaledVolume κ n
  have hA:A.IsHermitian := scaled_herm κ n
  have hs:(spectrum ℝ A).Finite := by rw [hA.spectrum_real_eq_range_eigenvalues];exact Set.finite_range _
  symm
  exact cfc_comp' (invBad ε (classicalVolume κ)) (fun x:ℝ=>x⁻¹) A ((hs.image (fun x:ℝ=>x⁻¹)).continuousOn _) (hs.continuousOn _) hA.isSelfAdjoint

theorem bad_mass_bound (κ ε:ℝ) (hκ:0<κ) (hε:0<ε) (n:ℕ) : badMass κ ε n≤((radius ε (classicalVolume κ))^2)⁻¹*energy (volumeCentered κ n) := by
  let A:=scaledVolume κ n
  let v:=normalized n
  let c:=classicalVolume κ
  have hA:A.IsHermitian := scaled_herm κ n
  unfold badMass
  rw [bad_rewrite]
  change energy (cfc (fun x:ℝ=>invBad ε c (x⁻¹)) A*ᵥv)≤((radius ε c)^2)⁻¹*energy (A*ᵥv-(c:ℂ) •v)
  rw [hA.cfc_eq,←centered_cfc A hA c v,spectral_energy,spectral_energy,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (inverse_bad_bound ε c (hA.eigenvalues i) hε (classical_pos_volume κ hκ)) (normSq_nonneg _)

theorem physical_inverse_in_probability (κ ε:ℝ) (hκ:0<κ) (hε:0<ε) : Tendsto (fun n:ℕ=>badMass κ ε (n+2)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>energy_nonneg _) (fun n=>bad_mass_bound κ ε hκ hε _)
  simpa only [mul_zero] using (volume_centered_limit κ hκ.le).const_mul ((radius ε (classicalVolume κ))^2)⁻¹

#print axioms inverse_scaling
#print axioms bad_mass_bound
#print axioms physical_inverse_in_probability
end
end LQG.Geometry.CoherentInverseVolumeProbability
