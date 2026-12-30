import LQG.Kinematics.SurfaceGaugeCovariance
import Mathlib.Analysis.Calculus.Deriv.Shift
/-! Ward selection for the true unbounded generator: every first flux
matrix element between spatial-Gauss states is zero on its maximal
domain. This does not force second moments or the area to vanish. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Reflection
open SpinAxis Spatial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable (n:Plane) (d:Point→Direction) (a:Point→ℝ)
theorem even_coeff (u v:Wilson.fixedSpace) (t:ℝ) :
    inner ℂ u.val (weighted n d a (-t) v.val)=inner ℂ u.val (weighted n d a t v.val) := by
  have h:=signed_moment n d a Set.univ u v t
  simpa only [weighted,signProfile,Set.mem_univ,ite_true,neg_mul,mul_neg] using h
theorem first_moment (u:Wilson.fixedSpace) (v:(Spectrum.generator n d a).domain) (gauss:v.val∈Wilson.fixedSpace) :
    inner ℂ u.val (Spectrum.generator n d a v)=0 := by
  let f:ℝ→ℂ:=fun t=>inner ℂ u.val (weighted n d a t v.val)
  have even:(fun t=>f (-t))=f:=funext (fun t=>even_coeff n d a u ⟨v.val,gauss⟩ t)
  have hD:HasDerivAt (fun t=>weighted n d a t v.val) (Complex.I • Spectrum.generator n d a v) 0 :=
    (Spectrum.strong n d a _ _).mpr (Diagonal.coefficients _ _ v)
  have h:=HasDerivAt.inner ℂ (hasDerivAt_const (0:ℝ) u.val) hD
  have hf:HasDerivAt f (Complex.I*inner ℂ u.val (Spectrum.generator n d a v)) 0:=by
    simpa only [f,inner_zero_left,zero_add,add_zero,inner_smul_right] using h
  have neg:=deriv_comp_neg f (0:ℝ)
  rw [even,neg_zero,hf.deriv] at neg
  apply (mul_eq_zero.mp (show Complex.I*inner ℂ u.val (Spectrum.generator n d a v)=0 by linear_combination neg/2)).resolve_left Complex.I_ne_zero

theorem orthogonal_flux (v:(Spectrum.generator n d a).domain) (gauss:v.val∈Wilson.fixedSpace) :
    Spectrum.generator n d a v∈Wilson.fixedSpaceᗮ :=
  fun u hu=>first_moment n d a ⟨u,hu⟩ v gauss
theorem gauss_projected_generator (v:(Spectrum.generator n d a).domain) (gauss:v.val∈Wilson.fixedSpace) :
    letI : CompleteSpace Wilson.fixedSpace:=Wilson.fixed_closed.completeSpace_coe
    Wilson.fixedSpace.orthogonalProjectionOnto (Spectrum.generator n d a v)=0 := by
  letI : CompleteSpace Wilson.fixedSpace:=Wilson.fixed_closed.completeSpace_coe
  exact Wilson.fixedSpace.orthogonalProjectionOnto_eq_zero_iff.mpr (orthogonal_flux n d a v gauss)
theorem gauss_eigenvalue_zero (v:(Spectrum.generator n d a).domain) (gauss:v.val∈Wilson.fixedSpace) (nz:v.val≠0)
    (r:ℝ) (ev:Spectrum.generator n d a v=(r:ℂ) • v.val) : r=0 := by
  have h:=first_moment n d a ⟨v.val,gauss⟩ v gauss
  rw [ev,inner_smul_right] at h
  exact_mod_cast (mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr nz)
#print axioms even_coeff
#print axioms gauss_projected_generator
#print axioms gauss_eigenvalue_zero
end LQG.Kinematics.Graph.PL.Surface.Reflection
