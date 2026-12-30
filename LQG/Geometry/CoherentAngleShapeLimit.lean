import LQG.Geometry.CoherentCosineShapeLimit
import LQG.Geometry.AngleReferenceLipschitz
import LQG.Geometry.AngleSpectral

namespace LQG.Geometry.CoherentAngleShapeLimit
noncomputable section
open Matrix Finset Complex Filter
open scoped Topology MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.CoherentCosineShapeLimit
open LQG.Geometry.CoherentAngleClosure (spin_eq)
open LQG.Geometry.CoherentAreaScale (normalized)
open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.NondegenerateCoherentTetra (gram_exact)
open LQG.Geometry.AngleMatrix (cosine cosine_herm cosine_spectrum)
open LQG.Geometry.AngleSpectral (angle)
open LQG.Geometry.AngleReferenceLipschitz (lip arccos_reference_sq)
open LQG.Geometry.CFCGeometryEnergy (energy spectral_energy)

theorem gram_interior (i j:Fin 4) (hij:i≠j) : -1<gram i j ∧ gram i j<1 := by
  rw [CoherentCosineShapeLimit.gram,gram_exact,if_neg hij]
  split_ifs <;> norm_num

def angleCentered (n:ℕ) (i j:Fin 4) := angle (pairedSpins n n) i j*ᵥnormalized n-(Real.arccos (gram i j):ℂ) •normalized n

private theorem cfc_shift {m:Type} [Fintype m] [DecidableEq m] (A:Mat m) (hA:A.IsHermitian) (f:ℝ→ℝ) (hf:Continuous f) (r:ℝ) (v:m→ℂ) :
    hA.cfc (fun x=>f x-r)*ᵥv=cfc f A*ᵥv-(r:ℂ) •v := by
  rw [←hA.cfc_eq,cfc_sub f (fun _=>r) A hf.continuousOn continuousOn_const,cfc_const r A hA.isSelfAdjoint,sub_mulVec,Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec]
  rfl

theorem angle_energy_bound (n:ℕ) (hn:0<n) (i j:Fin 4) (hij:i≠j) :
    energy (angleCentered n i j)≤(lip (gram i j))^2*energy (cosineCentered n i j) := by
  let s:=pairedSpins n n
  let A:=cosine s i j
  let α:=gram i j
  let v:=normalized n
  have hA : A.IsHermitian := cosine_herm _ _ _ hij
  have hα := gram_interior i j hij
  have hangle : angleCentered n i j=hA.cfc (fun x=>Real.arccos x-Real.arccos α)*ᵥv := by
    unfold angleCentered angle;exact (cfc_shift A hA Real.arccos Real.continuous_arccos (Real.arccos α) v).symm
  have hcos : cosineCentered n i j=hA.cfc (fun x=>x-α)*ᵥv := by
    rw [cfc_shift A hA (fun x:ℝ=>x) continuous_id α v,cfc_id' ℝ A hA.isSelfAdjoint]
    rfl
  rw [hangle,hcos,spectral_energy,spectral_energy,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  have hk := hA.eigenvalues_mem_spectrum_real k
  have hs_i : 0<s i := by simpa only [s,spin_eq] using hn
  have hs_j : 0<s j := by simpa only [s,spin_eq] using hn
  obtain ⟨hL,hR⟩:=cosine_spectrum s i j hij hs_i hs_j (hA.eigenvalues k) hk
  have h:=arccos_reference_sq hL hR hα.1 hα.2
  rw [mul_pow] at h
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (normSq_nonneg _)

theorem angle_energy_nonneg (n:ℕ) (i j:Fin 4) : 0≤ energy (angleCentered n i j) := by
  have h:=dotProduct_star_self_nonneg (angleCentered n i j)
  simpa [energy] using (Complex.le_def.mp h).1

theorem angle_shape_limit (i j:Fin 4) (hij:i≠j) : Tendsto (fun n:ℕ=>energy (angleCentered (n+2) i j)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>angle_energy_nonneg _ _ _) (fun n=>angle_energy_bound _ (by omega) _ _ hij)
  simpa only [mul_zero] using (cosine_shape_limit i j hij).const_mul ((lip (gram i j))^2)

def sixPairs : Finset (Fin 4×Fin 4) := univ.filter (fun p=>p.1<p.2)

theorem sixPairs_card : sixPairs.card=6 := by decide

theorem full_shape_limit : Tendsto (fun n:ℕ=>∑p∈sixPairs,energy (angleCentered (n+2) p.1 p.2)) atTop (𝓝 0) := by
  have h (p:Fin 4×Fin 4) (hp:p∈sixPairs) : Tendsto (fun n:ℕ=>energy (angleCentered (n+2) p.1 p.2)) atTop (𝓝 0) := angle_shape_limit _ _ (ne_of_lt (mem_filter.mp hp).2)
  simpa using tendsto_finsetSum sixPairs (fun p hp=>h p hp)

#print axioms angle_energy_bound
#print axioms angle_shape_limit
#print axioms full_shape_limit
end
end LQG.Geometry.CoherentAngleShapeLimit
