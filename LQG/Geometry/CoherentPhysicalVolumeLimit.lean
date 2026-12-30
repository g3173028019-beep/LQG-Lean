import LQG.Geometry.CoherentSqrtGeometryLimit

namespace LQG.Geometry.CoherentPhysicalVolumeLimit
noncomputable section
open Matrix Filter
open scoped Topology MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FourVolumeRegularizations
open LQG.Geometry.GaussSpectralTransfer
open LQG.Geometry.CoherentAreaScale (normalized normalized_gauss)
open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.CoherentGraspTransition (Q)
open LQG.Geometry.CoherentGraspMeanSquare (classical)
open LQG.Geometry.CoherentSqrtGeometryLimit
open LQG.Geometry.CFCGeometryEnergy (energy)
open LQG.Geometry.FluxTetrahedron (V)
open LQG.SpinFoam.Edge (Spins)

def physicalScale (n:ℕ) := (Real.sqrt ((n:ℝ)^3))⁻¹

def RSfactor (κ:ℝ) := Real.sqrt (κ^3/2)
def ALfactor (κ:ℝ) (T:Fin 4→V) := Real.sqrt (κ^3*|sigma T|/8)

theorem rootScaled (n:ℕ) : cfc (fun x:ℝ=>Real.sqrt |x|) (scaledQ n)=physicalScale n • cfc (fun x:ℝ=>Real.sqrt |x|) (Q n) := by
  let r:=((n:ℝ)^3)⁻¹
  have hr : 0≤ r := by unfold r;positivity
  have hQ := grasp_herm4 (pairedSpins n n)
  change cfc (fun x:ℝ=>Real.sqrt |x|) (r •Q n)=_
  rw [←cfc_comp_const_mul r (fun x:ℝ=>Real.sqrt |x|) (Q n) (by fun_prop) hQ.isSelfAdjoint]
  have hf : (fun x:ℝ=>Real.sqrt |r*x|)=fun x=>physicalScale n*Real.sqrt |x| := by
    funext x
    rw [abs_mul,abs_of_nonneg hr,Real.sqrt_mul hr]
    unfold physicalScale r
    rw [Real.sqrt_inv]
  rw [hf,cfc_const_mul (physicalScale n) (fun x:ℝ=>Real.sqrt |x|) (Q n) (by fun_prop)]

theorem RS_factor_on (κ:ℝ) (hκ:0≤κ) (n:Spins) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    RSvolume κ n*ᵥv=RSfactor κ • (cfc (fun x:ℝ=>Real.sqrt |x|) (g012 n)*ᵥv) := by
  rw [RS_on_gauss κ n v hv]
  have hf : (fun x:ℝ=>Real.sqrt (κ^3*(4*|x|)/8))=fun x=>RSfactor κ*Real.sqrt |x| := by
    funext x
    unfold RSfactor
    rw [←Real.sqrt_mul (by positivity:0≤κ^3/2)]
    apply congrArg Real.sqrt
    ring
  rw [hf,cfc_const_mul (RSfactor κ) (fun x:ℝ=>Real.sqrt |x|) (g012 n) (by fun_prop),smul_mulVec]

theorem AL_factor_on (κ:ℝ) (hκ:0≤κ) (n:Spins) (T:Fin 4→V) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    Vop κ n T*ᵥv=ALfactor κ T • (cfc (fun x:ℝ=>Real.sqrt |x|) (g012 n)*ᵥv) := by
  rw [AL_on_gauss κ n T v hv]
  have hf : (fun x:ℝ=>shape κ (sigma T*x))=fun x=>ALfactor κ T*Real.sqrt |x| := by
    funext x
    unfold shape ALfactor
    rw [abs_mul,←Real.sqrt_mul (by positivity:0≤κ^3*|sigma T|/8)]
    apply congrArg Real.sqrt
    ring
  rw [hf,cfc_const_mul (ALfactor κ T) (fun x:ℝ=>Real.sqrt |x|) (g012 n) (by fun_prop),smul_mulVec]

def RSError (κ:ℝ) (n:ℕ) := physicalScale n • (RSvolume κ (pairedSpins n n)*ᵥnormalized n)-(RSfactor κ*Real.sqrt classical) •normalized n

def ALError (κ:ℝ) (T:Fin 4→V) (n:ℕ) := physicalScale n • (Vop κ (pairedSpins n n) T*ᵥnormalized n)-(ALfactor κ T*Real.sqrt classical) •normalized n

theorem RS_error_eq (κ:ℝ) (hκ:0≤κ) (n:ℕ) : RSError κ n=RSfactor κ •sqrtError n := by
  unfold RSError
  rw [RS_factor_on κ hκ _ _ (normalized_gauss n)]
  change physicalScale n • (RSfactor κ • (cfc (fun x:ℝ=>Real.sqrt |x|) (Q n)*ᵥnormalized n))-(RSfactor κ*Real.sqrt classical) •normalized n=
    RSfactor κ • (cfc (fun x:ℝ=>Real.sqrt |x|) (scaledQ n)*ᵥnormalized n-(Real.sqrt classical) •normalized n)
  rw [rootScaled,smul_mulVec,smul_sub,smul_smul,smul_smul,smul_smul,mul_comm (physicalScale n) (RSfactor κ)]

theorem AL_error_eq (κ:ℝ) (hκ:0≤κ) (T:Fin 4→V) (n:ℕ) : ALError κ T n=ALfactor κ T •sqrtError n := by
  unfold ALError
  rw [AL_factor_on κ hκ _ T _ (normalized_gauss n)]
  change physicalScale n • (ALfactor κ T • (cfc (fun x:ℝ=>Real.sqrt |x|) (Q n)*ᵥnormalized n))-(ALfactor κ T*Real.sqrt classical) •normalized n=
    ALfactor κ T • (cfc (fun x:ℝ=>Real.sqrt |x|) (scaledQ n)*ᵥnormalized n-(Real.sqrt classical) •normalized n)
  rw [rootScaled,smul_mulVec,smul_sub,smul_smul,smul_smul,smul_smul,mul_comm (physicalScale n) (ALfactor κ T)]

theorem RS_classical_limit (κ:ℝ) (hκ:0≤κ) : Tendsto (fun n:ℕ=>energy (RSError κ (n+2))) atTop (𝓝 0) := by
  simp_rw [RS_error_eq κ hκ,real_smul_energy]
  simpa only [mul_zero] using sqrt_limit.const_mul ((RSfactor κ)^2)

theorem AL_classical_limit (κ:ℝ) (hκ:0≤κ) (T:Fin 4→V) : Tendsto (fun n:ℕ=>energy (ALError κ T (n+2))) atTop (𝓝 0) := by
  simp_rw [AL_error_eq κ hκ T,real_smul_energy]
  simpa only [mul_zero] using sqrt_limit.const_mul ((ALfactor κ T)^2)

#print axioms rootScaled
#print axioms RS_classical_limit
#print axioms AL_classical_limit
end
end LQG.Geometry.CoherentPhysicalVolumeLimit
