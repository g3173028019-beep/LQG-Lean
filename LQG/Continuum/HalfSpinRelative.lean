import LQG.Continuum.GroupDiffusion
/-! The half-integer obstruction is exactly one scalar, not one independent
gap per spin: remove the measured fundamental multiplier and every
half-integer *relative* generator and finite-time multiplier follows for
the same actual signed Haar faces at the fixed fugacity. -/
noncomputable section
open Filter Real Polynomial
open scoped Topology Interval
namespace LQG.Continuum.Angular
open HanFace CenterResidue

def slope (p:ℝ[X]) := (p.eval 1-p.eval (-1))/2

private theorem class_scale (l c:ℝ) (m:ℕ) (g:ℝ→ℝ) :
    classMean l (fun x=>c*g x) m=c*classMean l g m := by
  have h (u:ℝ):density l false (fun x=>c*g x) m u=c*density l false g m u := by unfold density;ring
  unfold classMean
  rw [intervalIntegral.integral_congr (fun u _=>h u),intervalIntegral.integral_const_mul];ring

private theorem class_sub (l:ℝ) (m:ℕ) {f g:ℝ→ℝ} (hf:Continuous f) (hg:Continuous g) :
    classMean l (fun x=>f x-g x) m=classMean l f m-classMean l g m := by
  have h (u:ℝ):density l false (fun x=>f x-g x) m u=density l false f m u-density l false g m u := by unfold density;ring
  have hc {z:ℝ→ℝ} (hz:Continuous z):Continuous (density l false z m) := by unfold density height orient;simp;fun_prop
  unfold classMean
  rw [intervalIntegral.integral_congr (fun u _=>h u),intervalIntegral.integral_sub (f:=density l false f m) (g:=density l false g m) ((hc hf).intervalIntegrable 0 Real.pi) ((hc hg).intervalIntegrable 0 Real.pi)];ring

/-- Linear interpolation at both centers reduces the remaining generator to
the expectation of x. No new semiclassical or bounded-spectrum assumption. -/
theorem residual_generator {t:ℝ} (ht:t∈band) (hz:eta t=0) (p:ℝ[X]) :
    Tendsto (fun m:ℕ=>(m:ℝ)*((p.eval 1-expectation (t^3/4) m (fun x=>p.eval x))-
        slope p*(1-expectation (t^3/4) m id))) atTop
      (𝓝 ((3/2:ℝ)*(p.derivative.eval 1-slope p))) := by
  let q:=p-C (slope p)*X
  have he:q.eval (-1)=q.eval 1 := by dsimp [q,slope];simp;ring
  have h:=polynomial_generator ht hz q he
  have hd:q.derivative.eval 1=p.derivative.eval 1-slope p := by simp [q,derivative_mul]
  rw [hd] at h
  apply h.congr;intro m
  have hf:(fun x=>q.eval x)=(fun x=>p.eval x-slope p*id x) := by funext x;simp [q]
  rw [hf];unfold expectation
  rw [class_sub _ _ (f:=fun x=>p.eval x) (g:=fun x=>slope p*id x) p.continuous ((continuous_const (y:=slope p)).mul continuous_id),class_scale]
  simp only [q,eval_sub,eval_mul,eval_C,eval_X,mul_one];ring

private theorem fund_poly : (fun x:ℝ=>(charPoly 1).eval x)=id := by funext x;norm_num [charPoly,Chebyshev.U_one];ring

private theorem odd_slope (r:ℕ) : slope (charPoly (2*r+1))=1 := by
  unfold slope
  rw [charPoly_eval_one]
  have he : (charPoly (2*r+1)).eval (-1)= -1 := by
    simp only [charPoly,eval_mul,eval_C,Chebyshev.U_eval_neg_one,Int.cast_negOnePow_natCast,Int.cast_natCast]
    rw [pow_succ,pow_mul];norm_num
    field_simp [show (2:ℝ)*(r:ℝ)+1+1≠0 by positivity]
    <;> ring
  rw [he];norm_num

def relativeGap (r:ℕ) := ((cas (2*r+1):ℝ)-3)/2

theorem half_relative_generator {t:ℝ} (ht:t∈band) (hz:eta t=0) (r:ℕ) :
    Tendsto (fun m:ℕ=>(m:ℝ)*(eigen (t^3/4) m 1-eigen (t^3/4) m (2*r+1))) atTop (𝓝 (relativeGap r)) := by
  have h:=residual_generator ht hz (charPoly (2*r+1))
  rw [odd_slope,charPoly_eval_one] at h
  have he:(3/2:ℝ)*((charPoly (2*r+1)).derivative.eval 1-1)=relativeGap r := by unfold relativeGap;linarith [charPoly_deriv (2*r+1)]
  rw [he] at h
  apply h.congr;intro m;unfold eigen;rw [fund_poly];ring

theorem half_ratio_generator {t:ℝ} (ht:t∈band) (hz:eta t=0) (r:ℕ) :
    Tendsto (fun m:ℕ=>(m:ℝ)*(1-eigen (t^3/4) m (2*r+1)/eigen (t^3/4) m 1)) atTop (𝓝 (relativeGap r)) := by
  let l:=t^3/4
  have hf:Tendsto (fun m=>eigen l m 1) atTop (𝓝 1) := by
    simpa only [l,eigen,charPoly_eval_one] using response_at_identity ht hz (charPoly 1).continuous
  have h:=(half_relative_generator ht hz r).div hf one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hf.eventually_ne one_ne_zero] with m hm
  change (m:ℝ)*(eigen l m 1-eigen l m (2*r+1))/eigen l m 1=(m:ℝ)*(1-eigen l m (2*r+1)/eigen l m 1)
  field_simp [hm]
#print axioms residual_generator
#print axioms half_relative_generator
#print axioms half_ratio_generator
end LQG.Continuum.Angular
