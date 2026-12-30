import LQG.SpinFoam.UnregulatedKernelIBP

/-! Weighted nonstationary integration by parts for the *same* power m
of the coherent kernel on either side. The quotient is the regular
lifted logarithmic symbol; the raw noncompact projective density may be
unbounded. Its derivatives enter only through the complete weighted
amplitude W. No lower bound on K is required by the integral identity. -/
namespace LQG.SpinFoam.KernelIBP
open Set MeasureTheory Function
open scoped ContDiff
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
theorem multiplicative_step(μ:Measure E)[μ.IsAddHaarMeasure]{f A W B:E→ℂ}{v:E}
    (sf:ContDiff ℝ ∞ f)(sw:ContDiff ℝ ∞ W)(wc:HasCompactSupport W)
    (sym:∀x,W x*dir f v x=A x*f x)(lift:∀x,dir W v x=B x)(m:ℕ):
    ((m+1:ℕ):ℂ)*moment μ f A (m+1) = -moment μ f B (m+1):=by
  let g:=fun x=>f x^(m+1)
  have sg:ContDiff ℝ ∞ g:=sf.pow _
  have dw:=dir_smooth sw v;have dg:=dir_smooth sg v
  have Q:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=μ) (v:=v) (f:=W) (g:=g)
    ((dw.continuous.mul sg.continuous).integrable_of_hasCompactSupport ((wc.fderiv_apply ℝ v).mul_right))
    ((sw.continuous.mul dg.continuous).integrable_of_hasCompactSupport wc.mul_right)
    ((sw.continuous.mul sg.continuous).integrable_of_hasCompactSupport wc.mul_right)
    (fun _ _=>sw.differentiable (by simp) _) (fun _ _=>sg.differentiable (by simp) _)
  have calcD(x:E):dir g v x=(m+1:ℕ)*(f x)^m*dir f v x:=by
    have H:=((sf.differentiable (by simp) x).hasFDerivAt.pow (m+1)).fderiv
    change fderiv ℝ (fun x=>f x^(m+1)) x v=_;simp [H,dir]
  have lh(x:E):W x*fderiv ℝ g x v=((m+1:ℕ):ℂ)*(f x^(m+1)*A x):=by
    change W x*dir g v x=_;rw [calcD,pow_succ];linear_combination ((m+1:ℕ):ℂ)*(f x)^m*sym x
  have rh(x:E):fderiv ℝ W x v*g x=f x^(m+1)*B x:=by change dir W v x*g x= _;rw [lift];ring
  simpa only [lh,rh,integral_const_mul,moment] using Q

/-- Iteration uses a common dominating *measure* rather than a uniform
constant times the generally infinite bare group volume. -/
theorem weighted_estimate(μ:Measure E)[μ.IsAddHaarMeasure]{f:E→ℂ}(A:ℕ→E→ℂ)(ρ:E→ℝ)(R:ℕ→ℝ)
    (integr:Integrable ρ μ)(non:∀x,0≤ρ x)(ceil:∀x,‖f x‖≤1)
    (bound:∀j x,‖A j x‖≤R j*ρ x)(pos:∀j,0≤R j)
    (rec:∀j m,((m+1:ℕ):ℂ)*moment μ f (A j) (m+1) = -moment μ f (A (j+1)) (m+1))(N m:ℕ):
    ((m+1:ℕ):ℝ)^N*‖moment μ f (A 0) (m+1)‖≤R N*(∫x,ρ x ∂μ):=by
  have step(j:ℕ):((m+1:ℕ):ℝ)*‖moment μ f (A j) (m+1)‖=‖moment μ f (A (j+1)) (m+1)‖:=by
    simpa only [norm_mul,norm_natCast,norm_neg] using congrArg norm (rec j m)
  have it(j:ℕ):((m+1:ℕ):ℝ)^j*‖moment μ f (A 0) (m+1)‖=‖moment μ f (A j) (m+1)‖:=by
    induction j with
    | zero=>simp
    | succ j h=>rw [pow_succ,mul_comm (_^j),mul_assoc,h,step]
  rw [it,←integral_const_mul]
  apply norm_integral_le_of_norm_le (integr.const_mul (R N))
  apply ae_of_all;intro x;rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ceil x))).trans (bound N x)
#print axioms multiplicative_step
#print axioms weighted_estimate
end
end LQG.SpinFoam.KernelIBP
