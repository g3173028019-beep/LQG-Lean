import LQG.Geometry.CoherentWedgeConcentration
import LQG.Geometry.CoherentClampedInverse
import LQG.Geometry.FiniteEnergyProduct

namespace LQG.Geometry.CoherentRegulatedRadicand
noncomputable section
open Matrix Filter Complex
open scoped Topology MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.CoherentAngleClosure (spin)
open LQG.Geometry.CoherentAreaScale (normalized)
open LQG.Geometry.CoherentCosineShapeLimit (gram)
open LQG.Geometry.CoherentAngleShapeLimit (gram_interior)
open LQG.Geometry.CoherentScaledWedge (scaledWedge scaled_nonneg)
open LQG.Geometry.CoherentWedgeConcentration (classicalWedge wedgeCentered wedge_uniform wedge_limit)
open LQG.Geometry.CoherentClampedInverse (clamp regulatedInverse regulatedCentered regulated_inverse_limit regulated_uniform)
open LQG.Geometry.CoherentScaledBianchiVolume (classicalVolume classical_pos_volume scaledVolume)
open LQG.Geometry.CoherentLowVolumeTail (energy_nonneg)
open LQG.Geometry.CFCGeometryEnergy (energy)
open LQG.Geometry.FiniteEnergyProduct

def RW (κ δ:ℝ) (n:ℕ) (i j:Fin 4) := regulatedInverse κ δ n*scaledWedge n i j

def rwCentered (κ δ:ℝ) (n:ℕ) (i j:Fin 4) := centered (RW κ δ n i j) ((classicalVolume κ)⁻¹*classicalWedge i j) (normalized n)

theorem rw_bound (κ δ:ℝ) (hδ:0<δ) (n:ℕ) (i j:Fin 4) :
    energy (rwCentered κ δ n i j)≤2*((δ⁻¹)^2*energy (wedgeCentered n i j)+(classicalWedge i j)^2*energy (regulatedCentered κ δ n)) :=
  product_energy_bound _ _ _ _ _ _ (regulated_uniform κ δ hδ n)

theorem rw_limit (κ δ:ℝ) (hκ:0≤κ) (hδ:0<δ) (hc:δ≤classicalVolume κ) (i j:Fin 4) (hij:i≠j) : Tendsto (fun n:ℕ=>energy (rwCentered κ δ (n+2) i j)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>energy_nonneg _) (fun n=>rw_bound κ δ hδ _ i j)
  simpa only [mul_zero,add_zero] using (((wedge_limit i j hij).const_mul ((δ⁻¹)^2)).add ((regulated_inverse_limit κ δ hκ hδ hc).const_mul ((classicalWedge i j)^2))).const_mul 2

theorem rw_uniform (κ δ:ℝ) (hδ:0<δ) (n:ℕ) (hn:2≤n) (i j:Fin 4) (hij:i≠j) (v:SpinBasis (spin n)→ℂ) : energy (RW κ δ n i j*ᵥv)≤(4*(δ⁻¹)^2)*energy v := by
  unfold RW
  rw [←mulVec_mulVec]
  calc
    _≤(δ⁻¹)^2*energy (scaledWedge n i j*ᵥv) := regulated_uniform κ δ hδ n _
    _≤(δ⁻¹)^2*(4*energy v) := mul_le_mul_of_nonneg_left (wedge_uniform n hn i j hij v) (sq_nonneg _)
    _=_ := by ring

def regulatedRad (κ δ:ℝ) (n:ℕ) (i j:Fin 4) := RW κ δ n i j*regulatedInverse κ δ n

def classicalRad (κ:ℝ) (i j:Fin 4) : ℝ := ((classicalVolume κ)⁻¹*classicalWedge i j)*(classicalVolume κ)⁻¹

def radCentered (κ δ:ℝ) (n:ℕ) (i j:Fin 4) := centered (regulatedRad κ δ n i j) (classicalRad κ i j) (normalized n)

theorem rad_bound (κ δ:ℝ) (hδ:0<δ) (n:ℕ) (hn:2≤n) (i j:Fin 4) (hij:i≠j) :
    energy (radCentered κ δ n i j)≤2*((4*(δ⁻¹)^2)*energy (regulatedCentered κ δ n)+((classicalVolume κ)⁻¹)^2*energy (rwCentered κ δ n i j)) := product_energy_bound _ _ _ _ _ _ (rw_uniform κ δ hδ n hn i j hij)

theorem rad_limit (κ δ:ℝ) (hκ:0≤κ) (hδ:0<δ) (hc:δ≤classicalVolume κ) (i j:Fin 4) (hij:i≠j) : Tendsto (fun n:ℕ=>energy (radCentered κ δ (n+2) i j)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>energy_nonneg _) (fun n=>rad_bound κ δ hδ _ (by omega) i j hij)
  simpa only [mul_zero,add_zero] using (((regulated_inverse_limit κ δ hκ hδ hc).const_mul (4*(δ⁻¹)^2)).add ((rw_limit κ δ hκ hδ hc i j hij).const_mul (((classicalVolume κ)⁻¹)^2))).const_mul 2

theorem regulatedRad_nonneg (κ δ:ℝ) (hδ:0<δ) (n:ℕ) (i j:Fin 4) (hij:i≠j) : 0 ≤ regulatedRad κ δ n i j := by
  let R:=regulatedInverse κ δ n
  have hp : 0 ≤ R := cfc_nonneg (fun x _=>by unfold clamp;exact inv_nonneg.mpr (hδ.le.trans (le_max_left _ _)))
  have hR:Rᴴ=R := hp.posSemidef.isHermitian.eq
  have h:=((LQG.Geometry.CoherentScaledWedge.scaled_nonneg n i j hij).posSemidef.conjTranspose_mul_mul_same R).nonneg
  change 0 ≤ R*scaledWedge n i j*R
  simpa only [hR] using h

theorem classicalRad_pos (κ:ℝ) (hκ:0<κ) (i j:Fin 4) (hij:i≠j) : 0<classicalRad κ i j := by
  have hV:=inv_pos.mpr (classical_pos_volume κ hκ)
  obtain ⟨hL,hR⟩:=gram_interior i j hij
  have hG : (gram i j)^2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr hR) (show 0 < 1+gram i j by linarith)]
  unfold classicalRad classicalWedge
  exact mul_pos (mul_pos hV (sub_pos.mpr hG)) hV

#print axioms rad_limit
#print axioms regulatedRad_nonneg
#print axioms classicalRad_pos
end
end LQG.Geometry.CoherentRegulatedRadicand
