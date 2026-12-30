import LQG.SpinFoam.HessianReadout
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! A verified second-order blow-up of the actual local logarithm.
A spin multiplier m shrinks every real group/ray tangent by 1/√m.
No assumption on definiteness of the quadratic attenuation is needed. -/
namespace LQG.SpinFoam.GroupHessian
open Complex MeasureTheory Filter Set
open scoped Topology
noncomputable section
def zoom(m:ℕ):ℝ:=Real.sqrt ((m:ℝ)⁻¹)
theorem zoom_square(m:ℕ):zoom m ^2=(m:ℝ)⁻¹:=Real.sq_sqrt (by positivity)
theorem zoom_limit:Tendsto zoom atTop (𝓝 0):=by
  have t:Tendsto (fun m:ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0):=by simpa only [one_div] using tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  unfold zoom;simpa only [Real.sqrt_zero,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp t
theorem second_blowup(f:ℝ→ℂ)(smooth:ContDiffAt ℝ 2 f 0)(zero:f 0=0)(crit:deriv f 0=0):
    Tendsto (fun m:ℕ=>(m:ℂ)*f (zoom m)) atTop (𝓝 (deriv (deriv f) 0/2)):=by
  obtain ⟨η,ηp,small⟩:=Metric.eventually_nhds_iff.mp (smooth.eventually (by decide))
  let U:=Metric.ball (0:ℝ) η
  have in0:(0:ℝ)∈U:=Metric.mem_ball_self ηp
  have co:ContDiffOn ℝ 2 f U:=fun x hx=>(small hx).contDiffWithinAt
  have l:=taylor_tendsto (convex_ball (0:ℝ) η) in0 co
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ ηp)] at l
  have t1:iteratedDerivWithin 1 f U 0=0:=by
    rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn (smooth.of_le (by decide)) in0];simpa using crit
  have t2:iteratedDerivWithin 2 f U 0=deriv (deriv f) 0:=by
    rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn smooth in0]
    calc _=deriv (iteratedDeriv 1 f) 0:=congrFun (iteratedDeriv_succ (n:=1) (f:=f)) 0
         _=_:=by rw [iteratedDeriv_one]
  have polynomial (t:ℝ):taylorWithinEval f 2 U 0 t=(t^2/2) • (deriv (deriv f) 0):=by
    simp only [show (2:ℕ)=1+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval,zero,t1,t2,smul_zero,zero_add,sub_zero]
    norm_num [div_eq_inv_mul]
  have J:=l.comp zoom_limit
  have E:∀ᶠ m:ℕ in atTop,(((zoom m-0)^2)⁻¹ • (f (zoom m)-taylorWithinEval f 2 U 0 (zoom m)))=
    (m:ℂ)*f (zoom m)-deriv (deriv f) 0/2:=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have ne:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
    rw [sub_zero,polynomial,zoom_square,inv_inv];simp only [Complex.real_smul,ofReal_natCast,ofReal_div,ofReal_inv,ofReal_ofNat];field_simp
  exact (tendsto_sub_nhds_zero_iff.mp (J.congr' E))
theorem path_blowup{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](F:E→ℂ)(s:ContDiffAt ℝ 2 F 0)(z:F 0=0)(stationary:fderiv ℝ F 0=0)(v:E):
    Tendsto (fun m:ℕ=>(m:ℂ)*F (zoom m • v)) atTop (𝓝 (hessian F v v/2)):=by
  let g:=fun t:ℝ=>t • v
  have c:ContDiff ℝ 2 g:=contDiff_id.smul contDiff_const
  have g0:g 0=0:=zero_smul _ _
  have d:=line_derivative v 0
  have S:ContDiffAt ℝ 2 F (g 0):=g0 ▸ s
  have one:=S.differentiableAt (by decide) |>.hasFDerivAt.comp_hasDerivAt 0 d
  have two:=curve_second d c.contDiffAt S
  have eq:deriv (deriv (fun t:ℝ=>F (g t))) 0=hessian F v v:=by simpa [g,zero_smul,hessian,stationary] using two
  rw [←eq];apply second_blowup _ (S.comp 0 c.contDiffAt) (by simp [g,z]);simpa [g,stationary] using one.deriv
#print axioms second_blowup
#print axioms path_blowup
end
end LQG.SpinFoam.GroupHessian
