import LQG.Geometry.CoherentRegulatedLength
import LQG.Geometry.BianchiLength

namespace LQG.Geometry.CoherentRegulatedLengthPhysical
noncomputable section
open Matrix Complex
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.AngleMatrix (c c_pos)
open LQG.Geometry.CoherentAngleClosure (spin)
open LQG.Geometry.CoherentPhysicalVolumeLimit (physicalScale)
open LQG.Geometry.CoherentScaledWedge (scaledWedge)
open LQG.Geometry.CoherentClampedInverse (regulatedInverse)
open LQG.Geometry.CoherentRegulatedRadicand (RW regulatedRad regulatedRad_nonneg)
open LQG.Geometry.CoherentRegulatedLength (dimensionlessLength)
open LQG.Geometry.BianchiLength (fluxNormSq)
open LQG.Geometry.WedgeFlux (normSquared)

def physicalRegulatedInverse (κ δ:ℝ) (n:ℕ) := physicalScale n •regulatedInverse κ δ n

def physicalRegulatedRad (κ δ:ℝ) (n:ℕ) (i j:Fin 4) := physicalRegulatedInverse κ δ n*fluxNormSq κ (spin n) i j*physicalRegulatedInverse κ δ n

def physicalRegulatedLength (κ δ:ℝ) (n:ℕ) (i j:Fin 4) := cfc (fun x:ℝ=>Real.sqrt x/2) (physicalRegulatedRad κ δ n i j)

theorem wedge_scale (n:ℕ) (hn:0<n) (i j:Fin 4) : normSquared (spin n) i j=(c n)^2 •scaledWedge n i j := by
  rw [scaledWedge,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ (c_pos n hn).ne'),one_smul]

theorem physical_rad_scale (κ δ:ℝ) (n:ℕ) (hn:0<n) (i j:Fin 4) : physicalRegulatedRad κ δ n i j=(κ^4*(physicalScale n)^2*(c n)^2) •regulatedRad κ δ n i j := by
  unfold physicalRegulatedRad physicalRegulatedInverse fluxNormSq regulatedRad RW
  rw [wedge_scale n hn i j]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1 <;> ring

theorem physical_length_scale (κ δ:ℝ) (hδ:0<δ) (n:ℕ) (hn:0<n) (i j:Fin 4) (hij:i≠j) :
    physicalRegulatedLength κ δ n i j=(κ^2*physicalScale n*c n/2) •dimensionlessLength κ δ n i j := by
  let A:=regulatedRad κ δ n i j
  let q:=κ^4*(physicalScale n)^2*(c n)^2
  have hA:A.IsHermitian:=(regulatedRad_nonneg κ δ hδ n i j hij).posSemidef.isHermitian
  have hq:0≤q := by unfold q;positivity
  have hs:0≤physicalScale n := by unfold physicalScale;positivity
  have hc:0≤c n := (c_pos n hn).le
  have hsq:Real.sqrt q=κ^2*physicalScale n*c n := by
    have he:q=(κ^2*physicalScale n*c n)^2 := by unfold q;ring
    rw [he,Real.sqrt_sq (by positivity)]
  unfold physicalRegulatedLength
  rw [physical_rad_scale κ δ n hn i j]
  change cfc (fun x:ℝ=>Real.sqrt x/2) (q •A)=(κ^2*physicalScale n*c n/2) •cfc Real.sqrt A
  rw [←cfc_comp_const_mul q (fun x:ℝ=>Real.sqrt x/2) A (by fun_prop) hA.isSelfAdjoint]
  have he:(fun x:ℝ=>Real.sqrt (q*x)/2)=fun x=>Real.sqrt q/2*Real.sqrt x := by funext x;rw [Real.sqrt_mul hq];ring
  rw [he,cfc_const_mul (Real.sqrt q/2) Real.sqrt A Real.continuous_sqrt.continuousOn,hsq]

#print axioms physical_rad_scale
#print axioms physical_length_scale
end
end LQG.Geometry.CoherentRegulatedLengthPhysical
