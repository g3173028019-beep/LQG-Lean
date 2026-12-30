import LQG.SpinFoam.AnnularTestFamilies
import LQG.SpinFoam.FresnelDilation
import LQG.SpinFoam.NonlinearSaddleZoom

/-! A genuine smooth dyadic cutoff, exactly telescoping on the 44 real
Lie/projective variables. Its difference vanishes on the full unit ball.
The m^22 normalized shell is therefore controlled by exactly one power
of (mr²)^(-1) after 23 integrations by parts, including the r^44
Jacobian. No absolute-integral saddle estimate is used. -/
namespace LQG.SpinFoam.KernelIBP
open GroupHessian MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
variable (μ:Measure E)[μ.IsAddHaarMeasure]
structure CoreCut(E:Type*)[NormedAddCommGroup E][NormedSpace ℝ E] where
  cut:E→ℂ
  smooth:ContDiff ℝ ∞ cut
  compact:HasCompactSupport cut
  one:∀y,‖y‖≤1→cut y=1
  bounded:∀y,‖cut y‖≤1
theorem core_exists:Nonempty (CoreCut E):=by
  obtain ⟨ξ,s,c,_,o,b⟩:=smooth_inner_cut (B:=E) (d:=1) (R:=2) (by norm_num)
  exact ⟨⟨ξ,s,c,fun y h=>o y (by simpa [mem_closedBall,dist_zero_right] using h),b⟩⟩
namespace CoreCut
variable (B:CoreCut E)
def shell(y:E):ℂ:=B.cut ((2:ℝ)⁻¹ • y)-B.cut y
theorem shell_one(y:E)(h:‖y‖≤1):B.shell y=0:=by
  have hv:‖(2:ℝ)⁻¹ • y‖≤1:=by rw [norm_smul,Real.norm_eq_abs];norm_num;linarith
  rw [shell,B.one y h,B.one _ hv,sub_self]
theorem shell_smooth:ContDiff ℝ ∞ B.shell:=(B.smooth.comp (contDiff_const.smul contDiff_id)).sub B.smooth
theorem shell_away:(0:E)∉tsupport B.shell:=by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [Metric.closedBall_mem_nhds (x:=(0:E)) (by norm_num : (0:ℝ)<1)] with y hy
  exact B.shell_one y (by simpa [Metric.mem_closedBall,dist_zero_right] using hy)
theorem shell_compact:HasCompactSupport B.shell:=by
  exact (B.compact.comp_smul (show ((2:ℝ)⁻¹)≠0 by norm_num)).sub B.compact
def outer(f A:E→ℂ)(m:ℕ)(r:ℝ):ℂ:=moment μ f (fun x=>B.shell (r⁻¹ • x)*A x) m
def core(f A:E→ℂ)(m:ℕ)(r:ℝ):ℂ:=moment μ f (fun x=>B.cut (r⁻¹ • x)*A x) m
theorem change_outer(f A:E→ℂ)(m:ℕ)(r:ℝ)(rp:0<r)(dim:Module.finrank ℝ E=44):
    B.outer μ f A m r=(r:ℂ)^44*(∫y,f (r • y)^m*(B.shell y*A (r • y)) ∂μ):=by
  let F:=fun q=>f q^m*(B.shell (r⁻¹ • q)*A q)
  have c(y:E):F (r • y)=f (r • y)^m*(B.shell y*A (r • y)):=by simp [F,smul_smul,rp.ne']
  have t:=Measure.integral_comp_smul_of_nonneg μ F r (hR:=rp.le)
  simp only [c,dim,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow] at t
  change (∫q,F q ∂μ)=_;rw [t,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr rp.ne')),one_mul]
theorem normalize_outer(f A:E→ℂ)(m:ℕ)(r:ℝ)(rp:0<r)(dim:Module.finrank ℝ E=44):
    ((m:ℝ)*r^2)*‖(m:ℂ)^22*B.outer μ f A m r‖=
     ((m:ℝ)*r^2)^23*‖∫y,f (r • y)^m*(B.shell y*A (r • y)) ∂μ‖:=by
  rw [B.change_outer μ f A m r rp dim]
  simp only [norm_mul,norm_pow,norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp];ring
theorem outer_empty{A:E→ℂ}(f:E→ℂ)(m:ℕ)(d r:ℝ)(dp:0<d)(rd:d<r)(sub:tsupport A⊆closedBall 0 d):
    B.outer μ f A m r=0:=by
  have rp:0<r:=dp.trans rd
  have z(x:E):B.shell (r⁻¹ • x)*A x=0:=by
    by_cases hx:x∈tsupport A
    · have n:‖x‖≤d:=by simpa [mem_closedBall,dist_zero_right] using sub hx
      have tiny:‖r⁻¹ • x‖≤1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),←div_eq_inv_mul,div_le_one rp];exact n.trans rd.le
      rw [B.shell_one _ tiny,zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  simp only [outer,moment,z,mul_zero,integral_zero]
end CoreCut
#print axioms CoreCut.normalize_outer
#print axioms CoreCut.outer_empty
end
end LQG.SpinFoam.KernelIBP
