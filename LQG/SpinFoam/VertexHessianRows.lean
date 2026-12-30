import LQG.SpinFoam.VertexChartAction
import LQG.SpinFoam.HessianReadout

/-! Read the previously measured physical attenuation and angular phase
response as entries of the *same* Fréchet Hessian of the sum of the ten
logarithms, using the common chart and the locally analytic centred log. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Filter Finset Benchmark Laplace
open scoped Topology BigOperators
noncomputable section

theorem atten_is_entry(γ:ℝ)(e:Face)(v:LieDomain):
   (hessian (entryLog γ e) v v).re=physicalAtten (velocity v) v.2 e:=by
  have H:=component_diagonal (entry_log_smooth γ e) v Complex.reCLM
  simpa only [Complex.reCLM_apply,entry_log_real,ends_line,physicalAtten] using H.symm

theorem normalized_log_slope{K:ℝ→ℂ}{r:ℂ}(D:DifferentiableAt ℝ K 0)(r0:r≠0)(slit:K 0/r∈slitPlane):
  deriv (fun s=>Complex.log (K s/r)) 0=deriv K 0/(K 0):=by
  have k0:K 0≠0:=by intro bad;apply slitPlane_ne_zero slit;rw [bad,zero_div]
  have h:=(D.hasDerivAt.div_const r).clog_real slit
  exact h.deriv.trans (by field_simp)

set_option maxHeartbeats 450000 in
theorem entry_probe_test(γ:ℝ)(n e:Face)(v:LieDomain)(z:ℂ):
    (fun t:ℝ=>(deriv (fun s:ℝ=>entryLog γ n (t • v+s • projectiveProbe e z)) 0).im)=ᶠ[𝓝 0]
      physicalTest (fieldK (spins n) (γ*((spins n:ℝ)/2)) (wedge n).xi (wedge n).eta)
        (commonMatrix (frames n.1.1) (velocity v n.1.1)) (commonMatrix (frames n.1.2) (velocity v n.1.2)) (atlas n).P (v.2 n) (if n=e then z else 0):=by
  let r:=entryK γ n 0
  have d:=entry_smooth_at γ n
  have T:Tendsto (fun t:ℝ=>t • v) (𝓝 0) (𝓝 0):=by simpa only [zero_smul] using (line_derivative v 0).continuousAt.tendsto
  have S:∀ᶠ x:LieDomain in 𝓝 0,entryK γ n x/r∈slitPlane:=
    (d.continuousAt.div_const r).tendsto.eventually (isOpen_slitPlane.mem_nhds (slit_center γ n))
  filter_upwards [T.eventually S,T.eventually (d.eventually (by decide))] with t ht hd
  let K:=fun s:ℝ=>entryK γ n (t • v+s • projectiveProbe e z)
  have H0:K 0=entryK γ n (t • v):=by simp only [K,zero_smul,add_zero]
  have DK:DifferentiableAt ℝ K 0:=by
    have d1:DifferentiableAt ℝ (entryK γ n) (t • v+(0:ℝ) • projectiveProbe e z):=by simpa only [zero_smul,add_zero] using hd.differentiableAt (by decide)
    have slope:=d1.hasFDerivAt.comp_hasDerivAt 0 (translate_derivative (t • v) (projectiveProbe e z))
    exact slope.differentiableAt
  have hp:K 0/r∈slitPlane:=by rw [H0];exact ht
  have N:=normalized_log_slope DK (critical_nonzero γ n) hp
  change (deriv (fun s=>Complex.log (K s/r)) 0).im=_
  rw [N];simp only [K,entryK,mixed_line,physicalTest]

theorem phase_is_entry(γ:ℝ)(n e:Face)(v:LieDomain)(z:ℂ):
  (hessian (entryLog γ n) v (projectiveProbe e z)).im=
    physicalMixed γ (velocity v) v.2 n (if n=e then z else 0):=by
  exact (component_mixed (entry_log_smooth γ n) v (projectiveProbe e z) imCLM).symm.trans (entry_probe_test γ n e v z).deriv_eq

theorem physical_mixed_zero(γ:ℝ)(V:Tet→Mat2)(w:Face→ℂ)(e:Face):
    physicalMixed γ V w e 0=0:=by
  have eq:(physicalTest (fieldK (spins e) (γ*((spins e:ℝ)/2)) (wedge e).xi (wedge e).eta)
    (commonMatrix (frames e.1.1) (V e.1.1)) (commonMatrix (frames e.1.2) (V e.1.2)) (atlas e).P (w e) 0)=(fun _:ℝ=>0):=by
    funext t;simp only [physicalTest,observed,sharedRay,mul_zero,add_zero,deriv_const,zero_div,zero_im]
  rw [physicalMixed,eq,deriv_const]

theorem vertex_attenuation(γ:ℝ)(v:LieDomain):
    (hessian (vertexLog γ) v v).re=∑ e,physicalAtten (velocity v) v.2 e:=by
  change (hessian (fun q=>∑e,entryLog γ e q) v v).re=_
  rw [hessian_finite_sum (entryLog γ) (entry_log_smooth γ)];simp only [Complex.re_sum,atten_is_entry]
theorem vertex_phase_row(γ:ℝ)(v:LieDomain)(e:Face)(z:ℂ):
    (hessian (vertexLog γ) v (projectiveProbe e z)).im=physicalMixed γ (velocity v) v.2 e z:=by
  change (hessian (fun q=>∑n,entryLog γ n q) v (projectiveProbe e z)).im=_
  rw [hessian_finite_sum (entryLog γ) (entry_log_smooth γ),Complex.im_sum]
  simp only [phase_is_entry]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ h;simp [h,physical_mixed_zero]
  · simp

#print axioms vertex_attenuation
#print axioms vertex_phase_row
end
end LQG.SpinFoam.GroupHessian
