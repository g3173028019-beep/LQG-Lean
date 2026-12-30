import LQG.SpinFoam.SuperpolynomialPatches
import LQG.SpinFoam.SmoothReggeKernel
import LQG.SpinFoam.IsolatedReggeSaddle
import LQG.SpinFoam.ReggeChartLebesgue

/-! Locally around each geometric Lorentzian saddle, every OTHER point
has a fixed open block on which all smooth compactly supported true
kernel integrals are superpolynomially small. No Gaussian is inserted.
The constants may diverge as the block approaches the saddle or infinity. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Filter Set MeasureTheory KernelIBP
open scoped Topology ContDiff
noncomputable section
variable (S:CriticalConfiguration)
attribute [local irreducible] relative action
theorem no_other_kernel_critical(p:Face→ℝ)(st:StationaryData p S.D)(cover:RapidityCover S.D.frame):
    ∀ᶠ x:LieDomain in 𝓝 0,x≠0→fderiv ℝ (S.relative p) x≠0:=by
  filter_upwards [S.isolated_stationary p st cover,(S.local_exp p).eventually_nhds,(S.action_smooth p).eventually (by decide)] with x crit eq sm nz
  have ds:fderiv ℝ (S.action p) x≠0:=mt crit.mp nz
  have D:HasFDerivAt (S.relative p) (Complex.exp (S.action p x) • fderiv ℝ (S.action p) x) x:=
    (sm.differentiableAt (by decide)).hasFDerivAt.cexp.congr_of_eventuallyEq eq
  rw [D.fderiv];exact smul_ne_zero (Complex.exp_ne_zero _) ds
theorem true_nonstationary_blocks(p:Face→ℝ)(st:StationaryData p S.D)(cover:RapidityCover S.D.frame):
    ∀ᶠ x:LieDomain in 𝓝 0,x≠0→∃U:Set LieDomain,IsOpen U ∧ x∈U ∧
      ∀ N:ℕ,∀ A:LieDomain→ℂ,ContDiff ℝ ∞ A→HasCompactSupport A→tsupport A⊆U→
      ∃C:ℝ,0≤C ∧ ∀m:ℕ,(m:ℝ)^N*‖∫q:LieDomain,(S.relative p q)^m*A q‖≤C:=by
  letI:=productVolume_haar
  filter_upwards [S.no_other_kernel_critical p st cover] with x reg nz
  have v:∃w:LieDomain,dir (S.relative p) w x≠0:=by
    by_contra! bad
    apply reg nz
    apply ContinuousLinearMap.ext;intro w;exact bad w
  obtain ⟨w,nonzero⟩:=v
  let U:Set LieDomain:={q | dir (S.relative p) w q≠0}
  refine ⟨U,isOpen_ne_fun (dir_smooth (S.relative_smooth p) w).continuous continuous_const,nonzero,?_⟩
  intro N A a ac sub
  exact all_order_decay volume (S.relative_smooth p) (S.relative_bounded p) N A a ac (fun q hq=>sub hq)
#print axioms no_other_kernel_critical
#print axioms true_nonstationary_blocks
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
