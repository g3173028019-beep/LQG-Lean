import LQG.Geometry.ActualVolume

/-! HLL (2005.00883v3, Eqs. 29,35,36) exact physical normalization of
the oriented AL local cubic on the group-derived magnetic matrices.
The dimensionless flux is t times the angular generator, where
t=ℓp²/a². Three factors (p+−p−)/4 give (βℓp²)^3/64 after the fiducial
a cancels. The actual physical AL scale is therefore βℓp²/2 in the
project's once-per-unordered-triple convention. -/
namespace LQG.Canonical.HLLActualVolumeScale
open Matrix
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FluxTetrahedron
noncomputable section
variable {E : Type} [Fintype E] [LinearOrder E]

def scale (κ : ℝ) := κ^3/8

def alScale (β lp2 : ℝ) : ℝ := β*lp2/2

theorem source_factor (β lp2 a : ℝ) (ha : a≠0) :
    β^3*a^6*(lp2/a^2/4)^3 = scale (alScale β lp2) := by
  unfold scale alScale
  field_simp
  <;> ring

theorem actual_scale (β lp2 : ℝ) :
    scale (alScale β lp2) = (β*lp2)^3/64 := by unfold scale alScale;ring

def hllSigned (β lp2 : ℝ) (n : E → ℕ) (T : E → V) :=
    (((β*lp2)^3/64 : ℝ) : ℂ) • actualQ n T

theorem volume_fourth (κ:ℝ) (hκ:0≤κ) (n:E→ℕ) (T:E→V) : (Vop κ n T*Vop κ n T)*(Vop κ n T*Vop κ n T)=(scale κ)^2 •(actualQ n T*actualQ n T) := by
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


/-- Exact positive quartic root relation on the actual magnetic
operators with physical coefficients, not a numerical eigenvalue proxy.
The overall sign from source-magnetic transpose is immaterial. -/
theorem volume_exact_fourth (β lp2 : ℝ) (hb : 0≤β) (hl : 0≤lp2)
    (n : E → ℕ) (T : E → V) :
    (Vop (alScale β lp2) n T * Vop (alScale β lp2) n T) *
      (Vop (alScale β lp2) n T * Vop (alScale β lp2) n T) =
        hllSigned β lp2 n T * hllSigned β lp2 n T := by
  rw [volume_fourth (alScale β lp2) (by unfold alScale;positivity),actual_scale,hllSigned]
  simp [smul_mul_assoc,mul_smul_comm,smul_smul,pow_two]
  change ((((β * lp2)^3/64 * ((β*lp2)^3/64) : ℝ) : ℂ)) • (actualQ n T * actualQ n T) = _
  push_cast
  rfl

theorem volume_positive (β lp2 : ℝ) (n : E → ℕ) (T : E → V) :
    0≤Vop (alScale β lp2) n T := V_positive _ _ _

#print axioms source_factor
#print axioms volume_exact_fourth
end
end LQG.Canonical.HLLActualVolumeScale
