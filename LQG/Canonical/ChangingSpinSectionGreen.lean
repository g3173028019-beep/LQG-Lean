import LQG.Canonical.ChangingSpinSections
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Filter
open scoped InnerProductSpace Topology
def finiteGreen(g:ℝ)(s:Finset Word)(z:ℂ):H→L[ℂ]H:= -resolvent (sectionH g s) z
theorem finite_eq(g c r:ℝ)(hr:0<r)(s:Finset Word)(f:H):
    sectionH g s (finiteGreen g s (spectralZ c r) f)=spectralZ c r •finiteGreen g s (spectralZ c r) f+f:=by
  let A:=sectionH g s;let z:=spectralZ c r
  have hz:z∈resolventSet ℂ A:=by
    have nz:z.im≠0:=by simp [z,spectralZ,hr.ne']
    have off:z∉spectrum ℂ A:=fun h=>nz (IsSelfAdjoint.im_eq_zero_of_mem_spectrum (a:=A) (z:=z) (section_sa g s) h)
    exact spectrum.notMem_iff.mp off
  have inv:=(spectrum.resolvent_eq_iff_mul_left_eq_one (b:=resolvent A z) hz).mp rfl
  have rel:=congrArg (fun T:H→L[ℂ]H=>T f) inv
  change z •(resolvent A z f)-A (resolvent A z f)=f at rel
  change A (-(resolvent A z f))=z •(-(resolvent A z f))+f
  rw [map_neg,smul_neg]
  calc _ = -(z •(resolvent A z f)) + (z •(resolvent A z f) - A (resolvent A z f)) := by abel
       _ = _ := by rw [rel]
theorem finite_lower(g c r:ℝ)(s:Finset Word)(x:H):
    r*‖x‖≤‖sectionH g s x-spectralZ c r •x‖:=by
  let A:=sectionH g s;let z:=spectralZ c r
  have hi:(inner ℂ (A x) x).im=0:= (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (section_sa g s)).im_inner_apply_self x
  have e:(inner ℂ (A x-z •x) x).im=r*‖x‖^2:=by
    rw [inner_sub_left,inner_smul_left,inner_self_eq_norm_sq_to_K]
    change (inner ℂ (A x) x-(starRingEnd ℂ) z*(Complex.ofReal ‖x‖)^2).im=_
    rw [←Complex.ofReal_pow,Complex.sub_im,hi,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_im];simp [z,spectralZ]
  by_cases h:‖x‖=0
  · rw [h,mul_zero];exact norm_nonneg _
  apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).mp
  calc
    _ = (inner ℂ (A x-z •x) x).im:=by rw [e];ring
    _ ≤ ‖inner ℂ (A x-z •x) x‖:=Complex.im_le_norm _
    _ ≤ _:=norm_inner_le_norm _ _
#print axioms finite_eq
#print axioms finite_lower
end
end LQG.Canonical.ChangingSpinTree
