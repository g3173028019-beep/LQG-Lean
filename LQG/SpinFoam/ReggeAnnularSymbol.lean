import LQG.SpinFoam.AnnularGradientScaling
import LQG.SpinFoam.NonstationaryReggeAnnulus
import LQG.SpinFoam.CompactNonstationaryCover

/-! At the central radius the resolved radial symbol of the genuine
EPRL wedge product is its coupled action Hessian, not an independently
postulated Taylor coefficient. Every nonzero annular direction therefore
has a nonvanishing component in the same small-scale symbol. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Filter Set KernelIBP Module
open scoped Topology ContDiff
noncomputable section
variable (S:CriticalConfiguration)
attribute [local irreducible] relative action
theorem relative_gradient_germ(p:Face→ℝ):
    fderiv ℝ (S.relative p)=ᶠ[𝓝 0] (fun x=>Complex.exp (S.action p x) • fderiv ℝ (S.action p) x):=by
  filter_upwards [(S.local_exp p).eventually_nhds,(S.action_smooth p).eventually (by decide)] with x eq sm
  exact ((sm.differentiableAt (by decide)).hasFDerivAt.cexp.congr_of_eventuallyEq eq).fderiv
theorem relative_gradient_zero(p:Face→ℝ)(st:StationaryData p S.D):fderiv ℝ (S.relative p) 0=0:=by
  rw [(S.relative_gradient_germ p).eq_of_nhds,S.action_gradient_zero p st,S.action_zero p,Complex.exp_zero,one_smul]
theorem relative_hessian_readout(p:Face→ℝ)(st:StationaryData p S.D)(y v:LieDomain):
    fderiv ℝ (dir (S.relative p) v) 0 y = hessian (S.action p) y v:=by
  have G:=((S.action_smooth p).differentiableAt (by decide)).hasFDerivAt.cexp
  have C:ContDiffAt ℝ 1 (fderiv ℝ (S.action p)) 0:=(S.action_smooth p).fderiv_right (by decide)
  have H:HasFDerivAt (fderiv ℝ (S.action p)) (hessian (S.action p)) 0:=C.differentiableAt_one.hasFDerivAt
  have HH:HasFDerivAt (fderiv ℝ (S.relative p)) (hessian (S.action p)) 0:=by
    apply HasFDerivAt.congr_of_eventuallyEq _ (S.relative_gradient_germ p)
    simpa only [Pi.smul_def',S.action_zero p,Complex.exp_zero,one_smul,S.action_gradient_zero p st,smul_zero,ContinuousLinearMap.smulRight_zero,add_zero] using G.smul H
  have V:HasFDerivAt (fun _:LieDomain=>v) (0:LieDomain→L[ℝ] LieDomain) 0:=hasFDerivAt_const v 0
  have E:=(HH.clm_apply V).fderiv
  change fderiv ℝ (fun x=>fderiv ℝ (S.relative p) x v) 0 y=_
  rw [E,ContinuousLinearMap.comp_zero,zero_add];rfl
theorem annular_symbol_nz {ι:Type*}[Fintype ι](b:Basis ι ℝ LieDomain)(p:Face→ℝ)(st:StationaryData p S.D)
    (cover:RapidityCover S.D.frame)(y:LieDomain)(nz:y≠0):∃i,radialGrad (S.relative p) (b i) (0,y)≠0:=by
  have reg:hessian (S.action p) y≠0:=by
    intro z;apply nz;apply S.real_hessian_injective p cover;rw [z,map_zero]
  obtain ⟨i,h⟩:=coordinate_cover b _ reg
  exact ⟨i,by rw [radialGrad_at_zero,S.relative_hessian_readout p st];exact h⟩
#print axioms relative_hessian_readout
#print axioms annular_symbol_nz
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
