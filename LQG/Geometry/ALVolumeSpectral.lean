import LQG.Geometry.ALFinite
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order

namespace LQG.Geometry.ALVolumeSpectral
noncomputable section
open Matrix Finset Unitary
open scoped MatrixOrder ComplexOrder
variable {m : Type} [Fintype m] [DecidableEq m]
abbrev Mat (m : Type) := Matrix m m ℂ

theorem function_on_eigen (A : Mat m) (hA : A.IsHermitian) (f : ℝ→ℝ)
    (v : m→ℂ) (r : ℝ) (hv : A *ᵥ v=(r:ℂ) • v) :
    hA.cfc f *ᵥ v=(f r:ℂ) • v := by
  let U : Mat m := hA.eigenvectorUnitary
  let D : Mat m := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  let w : m→ℂ := star U *ᵥ v
  have hunit : star U*U=1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hunit' : U*star U=1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdec : A=U*D*star U := by
    simpa only [U,D,conjStarAlgAut_apply] using hA.spectral_theorem
  have hprod : star U*A=D*star U := by
    rw [hdec,← mul_assoc,←mul_assoc,hunit,one_mul]
  have hw : D*ᵥw=(r:ℂ) • w := by
    calc
      _ = (D*star U)*ᵥv := by change D *ᵥ (star U *ᵥ v) = _; rw [mulVec_mulVec]
      _ = (star U*A)*ᵥv := by rw [hprod]
      _ = _ := by rw [←mulVec_mulVec,hv,mulVec_smul]
  have hwf : (diagonal (fun i=> (f (hA.eigenvalues i):ℂ)))*ᵥw=(f r:ℂ) • w := by
    funext i
    have hi : (hA.eigenvalues i:ℂ)*w i=(r:ℂ)*w i := by
      have hd := congrFun hw i
      simp only [D,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,Function.comp_apply] at hd
      change (RCLike.ofReal (hA.eigenvalues i):ℂ)*w i=(r:ℂ)*w i
      exact hd
    simp only [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    by_cases hn : w i=0
    · simp [hn]
    · have he := Complex.ofReal_injective (mul_right_cancel₀ hn hi)
      rw [he]
  have hdecf : hA.cfc f=U*diagonal (fun i=> (f (hA.eigenvalues i):ℂ))*star U := by
    simp only [Matrix.IsHermitian.cfc,conjStarAlgAut_apply,Function.comp_apply,U]
    rfl
  calc
    _ = U *ᵥ (diagonal (fun i=> (f (hA.eigenvalues i):ℂ))*ᵥw) := by
      rw [hdecf,←mulVec_mulVec,←mulVec_mulVec]
    _ = (f r:ℂ) • (U *ᵥ w) := by rw [hwf,mulVec_smul]
    _ = _ := by change (f r:ℂ) • (U *ᵥ (star U *ᵥ v)) = _; rw [mulVec_mulVec,hunit',one_mulVec]

def volume (A : Mat m) (hA : A.IsHermitian) := hA.cfc (fun x=>Real.sqrt |x|)
def inverseVolume (A : Mat m) (hA : A.IsHermitian) := hA.cfc (fun x=> (Real.sqrt |x|)⁻¹)

theorem volume_eigen (A : Mat m) (hA : A.IsHermitian) (v : m→ℂ) (r : ℝ)
    (hv : A*ᵥv=(r:ℂ) • v) :
    volume A hA*ᵥv=(Real.sqrt |r|:ℂ) • v :=
  function_on_eigen A hA _ v r hv

theorem volume_positive (A : Mat m) (hA : A.IsHermitian) : 0 ≤ volume A hA := by
  unfold volume
  rw [← hA.cfc_eq]
  exact cfc_nonneg (fun x _=>Real.sqrt_nonneg _)

theorem volume_square (A : Mat m) (hA : A.IsHermitian) :
    volume A hA * volume A hA = cfc (fun x:ℝ=>|x|) A := by
  unfold volume
  simp only [← hA.cfc_eq]
  rw [← cfc_mul (fun x:ℝ=>Real.sqrt |x|) (fun x:ℝ=>Real.sqrt |x|) A (by fun_prop) (by fun_prop)]
  apply cfc_congr
  intro x _
  exact Real.mul_self_sqrt (abs_nonneg x)

theorem opposite_same_volume (A : Mat m) (hA : A.IsHermitian)
    (h : ALFinite.cjM A = -A) (v : m→ℂ) (r : ℝ) (hv : v≠0)
    (he : A*ᵥv=(r:ℂ) • v) :
    volume A hA *ᵥ v=(Real.sqrt |r|:ℂ) • v ∧
    volume A hA *ᵥ (ALFinite.cjV v)=(Real.sqrt |r|:ℂ) • ALFinite.cjV v ∧ ALFinite.cjV v≠0 := by
  obtain ⟨he',hn⟩ := ALFinite.orientation_partner A h v r he hv
  refine ⟨volume_eigen A hA v r he,?_,hn⟩
  simpa only [abs_neg] using volume_eigen A hA _ (-r) he'

theorem inverse_volume_zero (A : Mat m) (hA : A.IsHermitian) (v : m→ℂ)
    (hv : A*ᵥv=0) : inverseVolume A hA*ᵥv=0 := by
  have h : A*ᵥv=((0:ℝ):ℂ) • v := by simpa using hv
  simpa [inverseVolume] using function_on_eigen A hA (fun x => (Real.sqrt |x|)⁻¹) v 0 h

#print axioms function_on_eigen
#print axioms volume_eigen
#print axioms volume_positive
#print axioms volume_square
#print axioms opposite_same_volume
#print axioms inverse_volume_zero
end
end LQG.Geometry.ALVolumeSpectral
