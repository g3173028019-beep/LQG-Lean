import LQG.SpinFoam.SmoothReggeKernel
import LQG.SpinFoam.ReggePhysicalDensity

/-! The actual local Haar times projective measure is smooth on the
entire exponential coordinate patch, and can be multiplied by the
genuine compactly supported stationary-phase test. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Finset
open scoped ContDiff BigOperators
noncomputable section
variable (S:CriticalConfiguration)
attribute [local irreducible] ray ends faceVolume measureDensity movingFrame
set_option maxHeartbeats 420000 in
theorem measureDensity_smooth:ContDiff ℝ ∞ S.measureDensity:=by
  have nn:ContDiff ℝ ∞ Complex.normSq:=(Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have size:ContDiff ℝ ∞ sizeSq:=(nn.comp contDiff_fst).add (nn.comp contDiff_snd)
  have e(f:Face):ContDiff ℝ ∞ (S.faceVolume f):=by
    have H:=S.all_ends f
    unfold faceVolume
    change ContDiff ℝ ∞ (fun q=>(sizeSq (S.ends f q).1*sizeSq (S.ends f q).2)⁻¹)
    exact ((size.comp H.fst).mul (size.comp H.snd)).inv (fun q=>(S.area_den_positive f q).ne')
  have n(i:Fin 4):ContDiff ℝ ∞ (fun q:LieDomain=>nodeWeight (orderTriple (q.1 i))):=by
    have H:ContDiff ℝ ∞ (fun q:LieDomain=>(q.1 i).1):=by fun_prop
    exact (contDiff_const.mul (Complex.reCLM.contDiff.comp H)).exp
  unfold measureDensity
  exact (contDiff_prod (t:=univ) (fun i _=>n i)).mul (contDiff_prod (t:=univ) (fun i _=>e i))
#print axioms measureDensity_smooth
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
