import LQG.SpinFoam.VertexLieDomain

/-! The ten genuine coherent kernels assembled in a single gauge-fixed
chart. Dividing each by its unit critical value puts its logarithm at 1
and avoids artificial principal-branch discontinuities at the saddle.
Its real part is the original logarithmic attenuation. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Filter Matrix Finset Benchmark Laplace
open scoped Topology BigOperators
noncomputable section

theorem node_smooth (i:Tet):ContDiff ℝ 2 (fun q:LieDomain=>node q i):=by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact contDiff_const
  · exact (contDiff_apply ℝ _ j).comp contDiff_fst

theorem raw_param_smooth (a b:Fin 2):
    ContDiff ℝ 2 (fun q:Triple=>raw 1 (readTriple q) 1 a b):=by
  fin_cases a <;>fin_cases b <;> simp [raw,readTriple,h,hi] <;> fun_prop
theorem entry_smooth(i:Tet)(a b:Fin 2):ContDiff ℝ 2 (fun q:LieDomain=>entryChart i q a b):=by
  simpa only [entryChart,Matrix.mul_apply] using! (ContDiff.sum (s:=univ) (fun j _=>
    contDiff_const.mul ((raw_param_smooth j b).comp (node_smooth i))))
theorem ray_chart_smooth(e:Face):ContDiff ℝ 2 (rayChart e):=by
  have Z:ContDiff ℝ 2 (fun q:LieDomain=>q.2 e):=(contDiff_apply ℝ _ e).comp contDiff_snd
  apply ContDiff.prodMk <;> simp only [rayChart,cutRay,sharedRay,transport] <;>fun_prop
theorem chart_end_smooth (e:Face):ContDiff ℝ 2 (chartEnds e):=by
  have one(i:Tet):ContDiff ℝ 2 (fun q:LieDomain=>act (entryChart i q) (rayChart e q)):=by
    exact (((entry_smooth i 0 0).mul (ray_chart_smooth e).fst).add ((entry_smooth i 0 1).mul (ray_chart_smooth e).snd)).prodMk
      (((entry_smooth i 1 0).mul (ray_chart_smooth e).fst).add ((entry_smooth i 1 1).mul (ray_chart_smooth e).snd))
  exact (one e.1.1).prodMk (one e.1.2)
theorem chart_center(e:Face):chartEnds e 0=(atlas e).ends 0 0 0 0:=by
  have h:=ends_line e (0:LieDomain) 0
  simp only [zero_smul] at h;rw [h]
  unfold WedgeAtlas.ends endPath
  rw [(match_left e 0 (by simp)).same,(match_right e 0 (by simp)).same,common_origin,common_origin,common_origin,common_origin]
  rfl

def entryK(γ:ℝ)(e:Face)(q:LieDomain):ℂ:=fieldK (spins e) (γ*((spins e:ℝ)/2)) (wedge e).xi (wedge e).eta (chartEnds e q)
def entryLog(γ:ℝ)(e:Face)(q:LieDomain):ℂ:=Complex.log (entryK γ e q / entryK γ e 0)
def vertexLog(γ:ℝ)(q:LieDomain):ℂ:=∑e,entryLog γ e q

theorem critical_norm(γ:ℝ)(e:Face):‖entryK γ e 0‖=1:=by
  have f:=(atlas e).center_facts 0 0 0
  have h:=coherentKernel_normSq (spins e) (γ*((spins e:ℝ)/2)) (chartEnds e 0).1 (chartEnds e 0).2 (wedge e).xi (wedge e).eta
  change normSq (entryK γ e 0)=_ at h
  rw [chart_center e,show wedgeRatio _ _ (wedge e).xi (wedge e).eta=1 from f.2.2,one_pow,normSq_eq_norm_sq] at h
  have z:=norm_nonneg (entryK γ e 0);nlinarith
theorem critical_nonzero(γ:ℝ)(e:Face):entryK γ e 0≠0:=by intro h;simpa [h] using critical_norm γ e
theorem entry_smooth_at(γ:ℝ)(e:Face):ContDiffAt ℝ 2 (entryK γ e) 0:=by
  have f:=(atlas e).center_facts 0 0 0
  have a:(chartEnds e 0).1≠(0,0):=by rw [chart_center];exact f.1
  have b:(chartEnds e 0).2≠(0,0):=by rw [chart_center];exact f.2.1
  exact (kernel_smooth _ _ _ _ a b).comp 0 (chart_end_smooth e).contDiffAt
theorem slit_center(γ:ℝ)(e:Face):entryK γ e 0 / entryK γ e 0∈Complex.slitPlane:=by
  rw [div_self (critical_nonzero γ e)];exact Complex.one_mem_slitPlane
theorem entry_log_smooth(γ:ℝ)(e:Face):ContDiffAt ℝ 2 (entryLog γ e) 0:=by
  let k:=entryK γ e
  have R:ContDiffAt ℝ 2 (fun q=>k q/k 0) 0:=by
    simp only [div_eq_mul_inv]
    exact (entry_smooth_at γ e).mul (contDiffAt_const (c:=(k 0)⁻¹))
  have S:ContDiffAt ℂ 2 Complex.log (k 0/k 0):=Complex.contDiffAt_log (slit_center γ e)
  have L:ContDiffAt ℝ 2 Complex.log (k 0/k 0):=S.restrict_scalars ℝ
  exact L.comp 0 R
theorem vertex_log_smooth(γ:ℝ):ContDiffAt ℝ 2 (vertexLog γ) 0:=ContDiffAt.sum (fun e _=>entry_log_smooth γ e)
theorem entry_log_real(γ:ℝ)(e:Face)(q:LieDomain):(entryLog γ e q).re=fieldReal (spins e) (wedge e).xi (wedge e).eta (chartEnds e q):=by
  rw [entryLog,Complex.log_re,norm_div,critical_norm,div_one,fieldReal]
  have h:=coherentKernel_normSq (spins e) (γ*((spins e:ℝ)/2)) (chartEnds e q).1 (chartEnds e q).2 (wedge e).xi (wedge e).eta
  change normSq (entryK γ e q)=_ at h
  rw [normSq_eq_norm_sq] at h;have r:=congrArg Real.log h
  rw [Real.log_pow,Real.log_pow] at r
  push_cast at r;linarith

#print axioms critical_norm
#print axioms vertex_log_smooth
#print axioms entry_log_real
end
end LQG.SpinFoam.GroupHessian
