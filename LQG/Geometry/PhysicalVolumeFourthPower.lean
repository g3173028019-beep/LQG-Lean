import LQG.Geometry.ActualVolume
import LQG.Geometry.PhysicalSignedVolumeRank

namespace LQG.Geometry.PhysicalVolumeFourthPower
noncomputable section
open Matrix Complex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FluxTetrahedron (V)
variable {ι:Type} [Fintype ι] [LinearOrder ι]

def scale (κ:ℝ) := κ^3/8

def signedRadius (κ ℓ:ℝ) := ℓ^2/scale κ

theorem scale_pos (κ:ℝ) (hκ:0<κ) : 0<scale κ := by unfold scale;positivity

theorem radius_pos (κ ℓ:ℝ) (hκ:0<κ) (hℓ:0<ℓ) : 0<signedRadius κ ℓ := div_pos (pow_pos hℓ 2) (scale_pos κ hκ)

theorem shape_radius (κ ℓ:ℝ) (hκ:0<κ) (hℓ:0<ℓ) : shape κ (signedRadius κ ℓ)=ℓ := by
  unfold shape
  rw [abs_of_pos (radius_pos κ ℓ hκ hℓ)]
  have he:κ^3*signedRadius κ ℓ/8=ℓ^2 := by unfold signedRadius scale;field_simp [pow_ne_zero _ hκ.ne'] <;> ring
  rw [he,Real.sqrt_sq hℓ.le]

theorem shape_negative_radius (κ ℓ:ℝ) (hκ:0<κ) (hℓ:0<ℓ) : shape κ (-signedRadius κ ℓ)=ℓ := by unfold shape;rw [abs_neg];exact shape_radius κ ℓ hκ hℓ

theorem volume_fourth (κ:ℝ) (hκ:0≤κ) (n:ι→ℕ) (T:ι→V) : (Vop κ n T*Vop κ n T)*(Vop κ n T*Vop κ n T)=(scale κ)^2 •(actualQ n T*actualQ n T) := by
  let Q:=actualQ n T
  rw [V_square κ hκ n T]
  change cfc (fun x:ℝ=>κ^3*|x|/8) Q*cfc (fun x:ℝ=>κ^3*|x|/8) Q=(scale κ)^2 •(Q*Q)
  rw [←cfc_mul _ _ Q (by fun_prop) (by fun_prop)]
  have he:(fun x:ℝ=>(κ^3*|x|/8)*(κ^3*|x|/8))=fun x=>(scale κ)^2*(x*x) := by
    funext x
    unfold scale
    calc
      _=(κ^3/8)^2*(|x| * |x|) := by ring
      _=_ := by rw [←pow_two,sq_abs]; ring
  rw [he,cfc_const_mul ((scale κ)^2) (fun x:ℝ=>x*x) Q (by fun_prop),cfc_mul (fun x:ℝ=>x) (fun x:ℝ=>x) Q continuous_id.continuousOn continuous_id.continuousOn,cfc_id' ℝ Q (LQG.Geometry.ActualVolume.herm n T).isSelfAdjoint]

theorem volume_eigen_square (κ ℓ:ℝ) (hκ:0<κ) (n:ι→ℕ) (T:ι→V) (v:SpinBasis n→ℂ) (he:Vop κ n T*ᵥv=(ℓ:ℂ) •v) :
    (actualQ n T*actualQ n T)*ᵥv=((signedRadius κ ℓ:ℂ)^2) •v := by
  have hV:((Vop κ n T*Vop κ n T)*(Vop κ n T*Vop κ n T))*ᵥv=((ℓ:ℂ)^4) •v := by
    simp only [←mulVec_mulVec,he,Matrix.mulVec_smul,smul_smul]
    congr 1 <;> ring
  rw [volume_fourth κ hκ.le n T,smul_mulVec] at hV
  have hα:(scale κ:ℂ)≠0 := by exact_mod_cast (scale_pos κ hκ).ne'
  have hV' : (scale κ:ℂ)^2 • ((actualQ n T*actualQ n T)*ᵥv)=((ℓ:ℂ)^4) •v := by exact_mod_cast hV
  have hsc:(scale κ:ℂ)^2*(signedRadius κ ℓ:ℂ)^2=(ℓ:ℂ)^4 := by unfold signedRadius;push_cast;field_simp [hα] <;> ring
  apply (smul_right_injective (SpinBasis n → ℂ) (pow_ne_zero 2 hα))
  change (scale κ:ℂ)^2 • ((actualQ n T*actualQ n T)*ᵥv)=(scale κ:ℂ)^2 •(((signedRadius κ ℓ:ℂ)^2) •v)
  rw [smul_smul,hsc]
  exact hV'

#print axioms volume_fourth
#print axioms volume_eigen_square
end
end LQG.Geometry.PhysicalVolumeFourthPower
