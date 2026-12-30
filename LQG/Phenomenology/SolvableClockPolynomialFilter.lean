import LQG.Phenomenology.SolvableClockAllVolumes

/-! # Coherent finite-volume preparation and detection as spectral filters
A complex polynomial in the physical k² variable can have a threshold
zero. Its exact order, rather than its polynomial degree, determines the
large clock-time transition amplitude. No positivity of phase weights
or analyticity of an arbitrary physical L² wave packet is assumed. -/
namespace LQG.Phenomenology.ClockReturn.Site
open Real Complex Filter Set MeasureTheory Polynomial
open scoped Topology
noncomputable section

def channel (m:ℕ)(p:ℂ[X])(s k:ℝ):ℂ:=p.eval ((k:ℂ)^2)*inserted m s k
def observed (m:ℕ)(p:ℂ[X])(s:ℝ):ℂ:=∫k in Ioi (0:ℝ),channel m p s k
def leading (m:ℕ):ℂ:=8*((m+2).factorial:ℂ)*I^(m+3)/(π:ℂ)

theorem channel_add (m:ℕ)(p q:ℂ[X])(s k:ℝ):channel m (p+q) s k=channel m p s k+channel m q s k:=by
  unfold channel;rw [eval_add,add_mul]

theorem channel_monomial (m n:ℕ)(a:ℂ)(s k:ℝ):channel m (monomial n a) s k=a*inserted (m+2*n) s k:=by
  unfold channel inserted;rw [eval_monomial,pow_add,pow_mul];ring

theorem channel_integrable (m:ℕ)(p:ℂ[X])(s:ℝ):IntegrableOn (channel m p s) (Ioi 0):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    rw [show channel m (p+q) s = fun k=>channel m p s k+channel m q s k from _root_.funext (channel_add m p q s)]
    exact hp.add hq
  | monomial n a=>
    rw [show channel m (monomial n a) s = fun k=>a*inserted (m+2*n) s k from _root_.funext (channel_monomial m n a s)]
    exact (inserted_integrable _ _).const_mul a

theorem observed_add (m:ℕ)(p q:ℂ[X])(s:ℝ):observed m (p+q) s=observed m p s+observed m q s:=by
  unfold observed;simp_rw [channel_add];exact integral_add (channel_integrable ..) (channel_integrable ..)

theorem observed_monomial (m n:ℕ)(a:ℂ)(s:ℝ):observed m (monomial n a) s=a*momentAmp (m+2*n) s:=by
  unfold observed momentAmp;simp_rw [channel_monomial];rw [integral_const_mul]

theorem subleading {m d:ℕ}(hd:0<d):Tendsto (fun s:ℝ=>(s:ℂ)^(m+3)*momentAmp (m+d) s) atTop (𝓝 0):=by
  have h0:Tendsto (fun s:ℝ=>(s:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (show Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero)
  have h:=(h0.pow d).mul (moment_tail (m+d))
  simp only [zero_pow hd.ne',zero_mul] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [show m+d+3=m+3+d by omega,pow_add,inv_pow]
  field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne']

theorem filter_limit (m:ℕ)(p:ℂ[X]):Tendsto (fun s:ℝ=>(s:ℂ)^(m+3)*observed m p s) atTop (𝓝 (p.eval 0*leading m)):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    rw [eval_add,add_mul];apply (hp.add hq).congr';filter_upwards [] with s
    rw [observed_add];ring
  | monomial n a=>
    by_cases hz:n=0
    · subst n;rw [eval_monomial,pow_zero,mul_one]
      apply ((moment_tail m).const_mul a).congr';filter_upwards [] with s
      rw [observed_monomial];simp only [mul_zero,add_zero];ring
    · rw [eval_monomial,zero_pow hz,mul_zero,zero_mul]
      have h:= (subleading (m:=m) (d:=2*n) (by omega)).const_mul a
      rw [mul_zero] at h;apply h.congr';filter_upwards [] with s;rw [observed_monomial];ring

theorem shift_factor (m:ℕ)(p:ℂ[X])(s:ℝ):observed 0 (X^m*p) s=observed (2*m) p s:=by
  apply setIntegral_congr_fun measurableSet_Ioi;intro k _
  unfold channel inserted;rw [eval_mul,eval_pow,eval_X,pow_mul];ring

theorem exact_filter_order (m:ℕ)(p:ℂ[X]):Tendsto
    (fun s:ℝ=>(s:ℂ)^(2*m+3)*observed 0 (X^m*p) s) atTop (𝓝 (p.eval 0*leading (2*m))):=by
  simp_rw [shift_factor];exact filter_limit _ _

end
end LQG.Phenomenology.ClockReturn.Site
#print axioms LQG.Phenomenology.ClockReturn.Site.exact_filter_order
