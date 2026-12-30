import LQG.SpinFoam.CriticalWedgeAtlas

/-! Reference phase, smooth local logarithm and the real attenuation
of the general geometric vertex, at the actual physical rays. Reference
phases may vary face by face. No choice of globally single-valued log
of a spin-foam action is made. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Matrix Finset Filter Laplace
open scoped Topology BigOperators
noncomputable section
variable (S:CriticalConfiguration)
def K(p:Face→ℝ)(e:Face)(x:LieDomain):ℂ:=fieldK (S.D.twoSpin e) (p e) (S.D.front e) (S.D.back e) (S.ends e x)
def logK(p:Face→ℝ)(e:Face)(x:LieDomain):ℂ:=Complex.log (S.K p e x/S.K p e 0)
def action(p:Face→ℝ)(x:LieDomain):ℂ:=∑e,S.logK p e x

theorem reference_unit(p:Face→ℝ)(e:Face):‖S.K p e 0‖=1:=by
  have facts:=(S.atlas e).center_facts 0 0 0
  have H:=coherentKernel_normSq (S.D.twoSpin e) (p e) (S.ends e 0).1 (S.ends e 0).2 (S.D.front e) (S.D.back e)
  change normSq (S.K p e 0)=_ at H
  rw [S.base e,show wedgeRatio _ _ (S.D.front e) (S.D.back e)=1 from facts.2.2,one_pow,normSq_eq_norm_sq] at H
  nlinarith [norm_nonneg (S.K p e 0)]
theorem reference_nz(p:Face→ℝ)(e:Face):S.K p e 0≠0:=by intro h;simpa [h] using S.reference_unit p e
theorem local_smooth(p:Face→ℝ)(e:Face):ContDiffAt ℝ 2 (S.K p e) 0:=by
  have facts:=(S.atlas e).center_facts 0 0 0
  have a:(S.ends e 0).1≠(0,0):=by rw [S.base];exact facts.1
  have b:(S.ends e 0).2≠(0,0):=by rw [S.base];exact facts.2.1
  exact (kernel_smooth _ _ _ _ a b).comp 0 (S.ends_smooth e).contDiffAt
theorem log_smooth(p:Face→ℝ)(e:Face):ContDiffAt ℝ 2 (S.logK p e) 0:=by
  let k:=S.K p e
  have R:ContDiffAt ℝ 2 (fun q=>k q/k 0) 0:=by
    simp only [div_eq_mul_inv];exact (S.local_smooth p e).mul (contDiffAt_const (c:=(k 0)⁻¹))
  have J:k 0/k 0∈slitPlane:=by rw [div_self (S.reference_nz p e)];exact one_mem_slitPlane
  have L:ContDiffAt ℝ 2 Complex.log (k 0/k 0):=(Complex.contDiffAt_log (n:=2) J).restrict_scalars ℝ
  exact L.comp 0 R
theorem action_smooth(p:Face→ℝ):ContDiffAt ℝ 2 (S.action p) 0:=ContDiffAt.sum (fun e _=>S.log_smooth p e)
theorem log_real(p:Face→ℝ)(e:Face)(x:LieDomain):(S.logK p e x).re=fieldReal (S.D.twoSpin e) (S.D.front e) (S.D.back e) (S.ends e x):=by
  rw [logK,Complex.log_re,norm_div,S.reference_unit,div_one,fieldReal]
  have h:=coherentKernel_normSq (S.D.twoSpin e) (p e) (S.ends e x).1 (S.ends e x).2 (S.D.front e) (S.D.back e)
  change normSq (S.K p e x)=_ at h;rw [normSq_eq_norm_sq] at h
  have r:=congrArg Real.log h;rw [Real.log_pow,Real.log_pow] at r;push_cast at r;linarith
theorem same_ray(e:Face):∃c:ℂ,c≠0 ∧ S.ray e 0=scale c (S.D.z e):=by
  obtain ⟨⟨c,hc⟩,_⟩:=(faceRatio_saturated S.D e).mp (S.saturates e)
  have c0:c≠0:=by intro bad;have q:=S.D.unitFront e;rw [hc,bad] at q;simp [scale,sizeSq] at q
  refine ⟨c,c0,?_⟩
  let X:=S.D.frame e.1.1
  let U:=unitAxes _ (S.D.unitFront e)
  have E:S.ray e 0=transport X⁻¹ (S.D.front e):=by
    change transport (X*U)⁻¹ (1,(1:ℂ)*(0:ℂ)+0*0)=_
    rw [_root_.mul_inv_rev,transport_mul_frame];simp only [mul_zero,zero_add]
    exact congrArg (transport X⁻¹) (axis_undo_star _ _)
  rw [E,hc,transport_scale,←transport_mul_frame];dsimp [X];rw [mul_inv_cancel]
  simp [transport,scale]

theorem reference_is_labelled(p:Face→ℝ)(e:Face):S.K p e 0=labelledFace p S.D e:=by
  obtain ⟨c,c0,chart⟩:=S.same_ray e
  have F(i:Tet):S.M i 0=(S.D.frame i).valᴴ:=by
    have t:=S.M_line i (0:LieDomain) 0;simpa only [zero_smul,common_origin] using t
  simp only [K,ends,F,adj_action,chart,fieldK,transport_scale,coherentKernel_scale _ _ c0];rfl

theorem true_integrand(p:Face→ℝ):
    (fun x:LieDomain=>Complex.exp (S.action p x)*labelledVertex p S.D)=ᶠ[𝓝 0] (fun x=>∏e,S.K p e x):=by
  have near:∀ᶠ x:LieDomain in 𝓝 0,∀e,S.K p e x≠0:=Filter.eventually_all.2 (fun e=>(S.local_smooth p e).continuousAt.eventually_ne (S.reference_nz p e))
  filter_upwards [near] with x hx
  simp only [action,exp_sum,logK,exp_log (div_ne_zero (hx _) (S.reference_nz p _)),labelledVertex,←S.reference_is_labelled,←prod_mul_distrib]
  apply prod_congr rfl;intro e _;exact div_mul_cancel₀ _ (S.reference_nz p e)

#print axioms reference_is_labelled
#print axioms true_integrand
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
