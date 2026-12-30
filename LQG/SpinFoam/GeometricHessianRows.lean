import LQG.SpinFoam.CriticalLogKernel

/-! Coupled Hessian entries for arbitrary positive incident spin labels
and opposite rapidity signs. The mixed derivative sees the genuine finite
magnetic phase and the shear part of both transported SL₂(C) frames. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Matrix Finset Filter Laplace
open scoped Topology BigOperators ComplexConjugate
noncomputable section
variable (S:CriticalConfiguration)

def jx(e:Face)(v:LieDomain):Jet:=(S.atlas e).jet (velocity v e.1.1)
def jy(e:Face)(v:LieDomain):Jet:=(S.atlas e).jet (velocity v e.1.2)
def attenuation(e:Face)(v:LieDomain):ℝ:=deriv (deriv (coupledAction (S.D.twoSpin e) 1 (conj (S.scaleS e)) one_ne_zero (S.atlas e).c (S.jx e v) (S.jy e v) (v.2 e))) 0
def angularRow(p:Face→ℝ)(e:Face)(v:LieDomain)(z:ℂ):ℝ:=deriv (probePhase (S.D.twoSpin e) (p e) 1 (conj (S.scaleS e)) (S.jx e v) (S.jy e v) (v.2 e) z) 0
def moving(p:Face→ℝ)(e:Face)(v:LieDomain)(z:ℂ):ℝ→ℝ:=
  physicalTest (fieldK (S.D.twoSpin e) (p e) (S.D.front e) (S.D.back e))
   (commonMatrix (S.D.frame e.1.1) (velocity v e.1.1)) (commonMatrix (S.D.frame e.1.2) (velocity v e.1.2)) (S.atlas e).P (v.2 e) z

theorem real_row(p:Face→ℝ)(e:Face)(v:LieDomain):(hessian (S.logK p e) v v).re=S.attenuation e v:=by
  have H:=component_diagonal (S.log_smooth p e) v Complex.reCLM
  have M:=(S.atlas e).compare_curvature (S.D.twoSpin e) (velocity v e.1.1) (velocity v e.1.2) (v.2 e) (S.left e _ (velocity_trace v e.1.1)) (S.right e _ (velocity_trace v e.1.2))
  apply Eq.trans _ M;simpa only [Complex.reCLM_apply,S.log_real,S.run_line,show (S.atlas e).ξ=S.D.front e from rfl,show (S.atlas e).η=S.D.back e from rfl] using! H.symm
theorem moving_angular(p:Face→ℝ)(e:Face)(v:LieDomain)(z:ℂ):deriv (S.moving p e v z) 0=S.angularRow p e v z:=
  (S.atlas e).compare_mixed (S.D.twoSpin e) (p e) (velocity v e.1.1) (velocity v e.1.2) (v.2 e) z
    (S.left e _ (velocity_trace v e.1.1)) (S.right e _ (velocity_trace v e.1.2))
theorem moving_zero(p:Face→ℝ)(e:Face)(v:LieDomain):S.angularRow p e v 0=0:=by
  rw [←S.moving_angular]
  have M:S.moving p e v 0=(fun _:ℝ=>0):=by
    funext t;simp only [moving,physicalTest,observed,sharedRay,mul_zero,add_zero,deriv_const,zero_div,zero_im]
  rw [M,deriv_const]

set_option maxHeartbeats 450000 in
theorem moving_test(p:Face→ℝ)(n e:Face)(v:LieDomain)(z:ℂ):
  (fun t:ℝ=>(deriv (fun s:ℝ=>S.logK p n (t • v+s • projectiveProbe e z)) 0).im)=ᶠ[𝓝 0] S.moving p n v (if n=e then z else 0):=by
  let r:=S.K p n 0
  have d:=S.local_smooth p n
  have T:Tendsto (fun t:ℝ=>t • v) (𝓝 0) (𝓝 0):=by simpa only [zero_smul] using (line_derivative v 0).continuousAt.tendsto
  have sr:S.K p n 0/r∈slitPlane:=by rw [show r=S.K p n 0 by rfl,div_self (S.reference_nz p n)];exact one_mem_slitPlane
  have J:∀ᶠ x:LieDomain in 𝓝 0,S.K p n x/r∈slitPlane:=(d.continuousAt.div_const r).tendsto.eventually (isOpen_slitPlane.mem_nhds sr)
  filter_upwards [T.eventually J,T.eventually (d.eventually (by decide))] with t ht hd
  let g:=fun s:ℝ=>S.K p n (t • v+s • projectiveProbe e z)
  have g0:g 0=S.K p n (t • v):=by simp only [g,zero_smul,add_zero]
  have dk:DifferentiableAt ℝ (S.K p n) (t • v+(0:ℝ) • projectiveProbe e z):=by
    simpa only [zero_smul,add_zero] using hd.differentiableAt (by decide)
  have slope:=dk.hasFDerivAt.comp_hasDerivAt 0 (translate_derivative (t • v) (projectiveProbe e z))
  have dk':DifferentiableAt ℝ g 0:=slope.differentiableAt
  have j0:g 0/r∈slitPlane:=by rw [g0];exact ht
  have k:=normalized_log_slope dk' (S.reference_nz p n) j0
  change (deriv (fun s=>Complex.log (g s/r)) 0).im=_
  rw [k];simp only [g,K,S.mixed_path,moving,physicalTest]
theorem imag_row(p:Face→ℝ)(n e:Face)(v:LieDomain)(z:ℂ):(hessian (S.logK p n) v (projectiveProbe e z)).im=S.angularRow p n v (if n=e then z else 0):=
 (component_mixed (S.log_smooth p n) v (projectiveProbe e z) imCLM).symm.trans ((S.moving_test p n e v z).deriv_eq.trans (S.moving_angular p n v _))

theorem total_real(p:Face→ℝ)(v:LieDomain):(hessian (S.action p) v v).re=∑e,S.attenuation e v:=by
  change (hessian (fun x=>∑e,S.logK p e x) v v).re=_
  rw [hessian_finite_sum (S.logK p) (S.log_smooth p)];simp only [Complex.re_sum,S.real_row]
theorem total_mixed(p:Face→ℝ)(e:Face)(v:LieDomain)(z:ℂ):(hessian (S.action p) v (projectiveProbe e z)).im=S.angularRow p e v z:=by
  change (hessian (fun x=>∑a,S.logK p a x) v (projectiveProbe e z)).im=_
  rw [hessian_finite_sum (S.logK p) (S.log_smooth p),Complex.im_sum];simp only [S.imag_row]
  rw [sum_eq_single e]
  · simp
  · intro b _ h;simp [h,S.moving_zero]
  · simp

#print axioms total_real
#print axioms total_mixed
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
