import LQG.Geometry.WedgeFlux
import LQG.Geometry.FourVolumeRegularizations

namespace LQG.Geometry.BianchiLength
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.FourVolumeRegularizations LQG.Geometry.WedgeFlux

theorem RSvolume_nonneg (κ:ℝ) (n:Fin 4→ℕ) : 0≤RSvolume κ n :=
  cfc_nonneg (fun x _=>Real.sqrt_nonneg _)

/-- Bianchi 0806.4710 Eq.61 uses four ascending triples with 8·3!
 in the denominator. Keep that explicit normalization rather than changing
 the existing graph-projective RS operator (which absorbed 3!). -/
def volume (κ:ℝ) (n:Fin 4→ℕ) := (1/Real.sqrt 6:ℝ) • RSvolume κ n

theorem volume_nonneg (κ:ℝ) (n:Fin 4→ℕ) : 0≤volume κ n :=
  ((RSvolume_nonneg κ n).posSemidef.smul (by positivity : 0≤1/Real.sqrt (6:ℝ))).nonneg

def inverse (κ:ℝ) (n:Fin 4→ℕ) := cfc (fun x:ℝ=>x⁻¹) (volume κ n)

theorem inverse_nonneg (κ:ℝ) (n:Fin 4→ℕ) : 0 ≤ inverse κ n :=
  cfc_nonneg (fun x hx=>inv_nonneg.mpr (spectrum_nonneg_of_nonneg (volume_nonneg κ n) hx))

def fluxNormSq (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) := (κ^4:ℝ) • normSquared n i j

/-- Bianchi's symmetric inverse-volume ordering, Eq.37; physical
 Y=(8πγℓ_P²)^2 (J_i×J_j) and κ carries area units. -/
def lengthRad (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) :=
  inverse κ n * fluxNormSq κ n i j * inverse κ n

def length (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) := cfc (fun x:ℝ=>Real.sqrt x/2) (lengthRad κ n i j)

theorem rad_nonneg (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) (hij:i≠j) : 0≤lengthRad κ n i j := by
  have hY : (fluxNormSq κ n i j).PosSemidef :=
    (actual_norm_nonneg n i j hij).posSemidef.smul (by positivity : 0≤κ^4)
  have hI : (inverse κ n)ᴴ=inverse κ n := by simpa using (inverse_nonneg κ n).isHermitian.eq
  simpa only [lengthRad,hI] using (hY.conjTranspose_mul_mul_same (inverse κ n)).nonneg

theorem length_nonneg (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) : 0≤length κ n i j :=
  cfc_nonneg (fun x _=>div_nonneg (Real.sqrt_nonneg x) (by norm_num))

theorem grasp_commutes (n:Fin 4→ℕ) (t:Triple (Fin 4)) (a:Axis) : Commute (grasp (geomLegs n) t) (∑ k,geomLegs n k a) := by
  have h:=invariant_grasp (geomLegs n) t (fun b=>∑ k,geomLegs n k b)
    (fun b i c=>LQG.Geometry.FiniteLegGauss.total_br (dim n) (fun k=>LQG.Geometry.SpinParity.localSpin (n k)) (fun k=>local_lie (n k)) i b c) a
  exact (sub_eq_zero.mp h).symm

theorem RSrad_commutes (n:Fin 4→ℕ) (a:Axis) : Commute (RSrad n) (∑ k,geomLegs n k a) := by
  have h (t:Triple (Fin 4)) : Commute (absG n t) (∑ k,geomLegs n k a) := (grasp_commutes n t a).cfc_real (fun x=>|x|)
  exact ((h (0,1,2)).add_left (h (0,1,3))).add_left (h (0,2,3)) |>.add_left (h (1,2,3))

theorem volume_commutes (κ:ℝ) (n:Fin 4→ℕ) (a:Axis) : Commute (volume κ n) (∑ k,geomLegs n k a) := by
  have h : Commute (RSvolume κ n) (∑ k,geomLegs n k a) := (RSrad_commutes n a).cfc_real _
  unfold volume Commute SemiconjBy
  rw [smul_mul_assoc,mul_smul_comm,h.eq]

theorem inverse_commutes (κ:ℝ) (n:Fin 4→ℕ) (a:Axis) : Commute (inverse κ n) (∑ k,geomLegs n k a) :=
  (volume_commutes κ n a).cfc_real _

theorem rad_commutes (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) (hij:i≠j) (a:Axis) :
    Commute (lengthRad κ n i j) (∑ k,geomLegs n k a) := by
  have hI:=inverse_commutes κ n a
  have hY:Commute (fluxNormSq κ n i j) (∑ k,geomLegs n k a) := by
    unfold fluxNormSq Commute SemiconjBy
    rw [smul_mul_assoc,mul_smul_comm,(norm_commutes n i j hij a).eq]
  exact (hI.mul_left hY).mul_left hI

theorem length_gauss (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) (hij:i≠j) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    gauss (geomLegs n) (length κ n i j*ᵥv) := by
  intro a
  unfold length
  have h := (rad_commutes κ n i j hij a).cfc_real (fun x:ℝ=>Real.sqrt x/2)
  rw [mulVec_mulVec,←h.eq,←mulVec_mulVec,hv a,mulVec_zero]

theorem inv_eigen (κ:ℝ) (n:Fin 4→ℕ) (v:SpinBasis n→ℂ) (lam:ℝ)
    (h:volume κ n*ᵥv=(lam:ℂ) • v) : inverse κ n*ᵥv=((lam⁻¹:ℝ):ℂ) • v := by
  unfold inverse
  have hH : (volume κ n).IsHermitian := by simpa using (volume_nonneg κ n).isHermitian
  rw [hH.cfc_eq]
  exact ALVolumeSpectral.function_on_eigen _ _ _ _ _ h

theorem rad_eigen (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) (v:SpinBasis n→ℂ) (lam y:ℝ)
    (hV:volume κ n*ᵥv=(lam:ℂ) • v) (hY:normSquared n i j*ᵥv=(y:ℂ) • v) :
    lengthRad κ n i j*ᵥv=((lam⁻¹*(κ^4*y)*lam⁻¹:ℝ):ℂ) • v := by
  have hI:=inv_eigen κ n v lam hV
  have hW : fluxNormSq κ n i j*ᵥv=((κ^4*y:ℝ):ℂ) • v := by
    change (((κ^4:ℝ):ℂ) • normSquared n i j)*ᵥv=_
    rw [smul_mulVec,hY,smul_smul,Complex.ofReal_mul]
  unfold lengthRad
  simp only [←mulVec_mulVec,hI,hW,mulVec_smul,smul_smul]
  push_cast
  congr 1 <;>ring

theorem length_eigen (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) (hij:i≠j) (v:SpinBasis n→ℂ) (lam y:ℝ)
    (hV:volume κ n*ᵥv=(lam:ℂ) • v) (hY:normSquared n i j*ᵥv=(y:ℂ) • v) :
    length κ n i j*ᵥv=((Real.sqrt (lam⁻¹*(κ^4*y)*lam⁻¹)/2:ℝ):ℂ) • v := by
  unfold length
  have hH : (lengthRad κ n i j).IsHermitian := by simpa using (rad_nonneg κ n i j hij).isHermitian
  rw [hH.cfc_eq]
  exact ALVolumeSpectral.function_on_eigen _ _ _ _ _ (rad_eigen κ n i j v lam y hV hY)

theorem zero_volume_zero_length (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) (hij:i≠j) (v:SpinBasis n→ℂ)
    (hv:volume κ n*ᵥv=0) : length κ n i j*ᵥv=0 := by
  have h : inverse κ n*ᵥv=0 := by simpa using inv_eigen κ n v 0 (by simpa using hv)
  have hr : lengthRad κ n i j*ᵥv=0 := by simp [lengthRad,←mulVec_mulVec,h]
  unfold length
  have hH : (lengthRad κ n i j).IsHermitian := by simpa using (rad_nonneg κ n i j hij).isHermitian
  rw [hH.cfc_eq]
  simpa using ALVolumeSpectral.function_on_eigen _ hH (fun x=>Real.sqrt x/2) v 0 (by simpa using hr)

#print axioms rad_nonneg
#print axioms length_gauss
#print axioms length_eigen
#print axioms zero_volume_zero_length
end
end LQG.Geometry.BianchiLength
