import LQG.Geometry.CoherentRegulatedRadicand

namespace LQG.Geometry.CoherentRegulatedLength
noncomputable section
open Matrix Finset Complex Filter
open scoped Topology MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.CoherentAreaScale (normalized)
open LQG.Geometry.CoherentAngleClosure (spin)
open LQG.Geometry.CoherentScaledBianchiVolume (classicalVolume)
open LQG.Geometry.CoherentRegulatedRadicand
open LQG.Geometry.CoherentWedgeConcentration (shift_function)
open LQG.Geometry.CoherentLowVolumeTail (centered_cfc energy_nonneg)
open LQG.Geometry.CFCGeometryEnergy

def dimensionlessLength (κ δ:ℝ) (n:ℕ) (i j:Fin 4) := cfc Real.sqrt (regulatedRad κ δ n i j)

def lengthCentered (κ δ:ℝ) (n:ℕ) (i j:Fin 4) := dimensionlessLength κ δ n i j*ᵥnormalized n-(Real.sqrt (classicalRad κ i j):ℂ) •normalized n

theorem length_bound (κ δ:ℝ) (hκ:0<κ) (hδ:0<δ) (n:ℕ) (i j:Fin 4) (hij:i≠j) : energy (lengthCentered κ δ n i j)≤(classicalRad κ i j)⁻¹*energy (radCentered κ δ n i j) := by
  let A:=regulatedRad κ δ n i j
  let r:=classicalRad κ i j
  let v:=normalized n
  have hpos : 0 ≤ A := regulatedRad_nonneg κ δ hδ n i j hij
  have hA:A.IsHermitian := hpos.posSemidef.isHermitian
  have hr:0<r := classicalRad_pos κ hκ i j hij
  have hL:lengthCentered κ δ n i j=hA.cfc (fun x=>Real.sqrt x-Real.sqrt r)*ᵥv := (shift_function A hA Real.sqrt Real.continuous_sqrt (Real.sqrt r) v).symm
  have hE:radCentered κ δ n i j=hA.cfc (fun x=>x-r)*ᵥv := (centered_cfc A hA r v).symm
  rw [hL,hE,spectral_energy,spectral_energy,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  have hx:0≤hA.eigenvalues k := spectrum_nonneg_of_nonneg hpos (hA.eigenvalues_mem_spectrum_real k)
  have hh:=scalar_sqrt_error hr (hA.eigenvalues k)
  rw [abs_of_nonneg hx,div_eq_mul_inv,mul_comm ((hA.eigenvalues k-r)^2) (r⁻¹)] at hh
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (normSq_nonneg _)

theorem dimensionless_length_limit (κ δ:ℝ) (hκ:0<κ) (hδ:0<δ) (hc:δ≤classicalVolume κ) (i j:Fin 4) (hij:i≠j) : Tendsto (fun n:ℕ=>energy (lengthCentered κ δ (n+2) i j)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>energy_nonneg _) (fun n=>length_bound κ δ hκ hδ _ i j hij)
  simpa only [mul_zero] using (rad_limit κ δ hκ.le hδ hc i j hij).const_mul ((classicalRad κ i j)⁻¹)

#print axioms length_bound
#print axioms dimensionless_length_limit
end
end LQG.Geometry.CoherentRegulatedLength
