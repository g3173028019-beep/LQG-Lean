import LQG.Phenomenology.SolvableClockPolynomialFilter

/-! # Clock propagator between any two fixed physical nonzero volumes
The sole physical spectral input is Craig's positive-frequency resolution
of Θ, with its true first-site weight already checked. Every other site
is a proved finite polynomial in that *same* concrete Θ acting on |1⟩.
Consequently no independent assumption about high-volume threshold data
or state-dependent decay constants enters. Indices i,j begin at zero. -/
namespace LQG.Phenomenology.ClockReturn.Site
open Real Complex Filter Set MeasureTheory Polynomial
open scoped Topology BigOperators ComplexConjugate
noncomputable section

def detector (i j:ℕ):ℂ[X]:=(statePoly i*statePoly j).map Complex.ofRealHom
def transition (i j:ℕ)(s:ℝ):ℂ:=observed 0 (detector i j) s
def strength (i j:ℕ):ℝ:=threshold i*threshold j
def rate (i j:ℕ):ℝ:=256/π^2*strength i j^2

theorem detector_on_shell (i j:ℕ)(x:ℝ):(detector i j).eval (x:ℂ)=
    (((statePoly i).eval x*(statePoly j).eval x:ℝ):ℂ):=by
  unfold detector;change ((statePoly i*statePoly j).map Complex.ofRealHom).eval (Complex.ofRealHom x)=_
  rw [Polynomial.eval_map_apply,eval_mul];rfl

theorem time_integral (i j:ℕ)(s:ℝ):transition i j s=
    ∫k in Ioi (0:ℝ),(((statePoly i).eval (k^2)*(statePoly j).eval (k^2)*firstWeight k:ℝ):ℂ)*Complex.exp (I*(s:ℂ)*k):=by
  unfold transition observed;apply setIntegral_congr_fun measurableSet_Ioi;intro k _
  unfold channel inserted;rw [←Complex.ofReal_pow,detector_on_shell,pow_zero,one_mul];push_cast;ring

/-- For any real folded eigenbasis of the physical row and measured first-site
    weight, these are its actual matrix coefficients, not independent fitted curves. -/
theorem spectral_matrix (u:ℝ→Core)
    (eig:∀k>0,theta (u k)=k^2 • u k)(ground:∀k>0,(u k 0)^2=firstWeight k)(i j:ℕ)(s:ℝ):
    (∫k in Ioi (0:ℝ),((u k i*u k j:ℝ):ℂ)*Complex.exp (I*(s:ℂ)*k))=transition i j s:=by
  rw [time_integral];apply setIntegral_congr_fun measurableSet_Ioi;intro k hk
  dsimp only;rw [mode_from_first _ _ (eig k hk) i,mode_from_first _ _ (eig k hk) j,←ground k hk];push_cast;ring

theorem mode_tail (i j:ℕ):Tendsto (fun s:ℝ=>(s:ℂ)^3*transition i j s) atTop
    (𝓝 ((strength i j:ℂ)*(-16*I/(π:ℂ)))):=by
  have h:=filter_limit 0 (detector i j)
  have hc:leading 0= -16*I/(π:ℂ):=by norm_num [leading,Nat.factorial,pow_succ,Complex.I_mul_I]
  rw [show (detector i j).eval 0=(strength i j:ℂ) by
    rw [←Complex.ofReal_zero,detector_on_shell,verified_threshold,verified_threshold];rfl,hc] at h
  exact h

theorem mode_probability (i j:ℕ):Tendsto (fun s:ℝ=>s^6*‖transition i j s‖^2) atTop (𝓝 (rate i j)):=by
  have h:=(mode_tail i j).norm.pow 2
  have he:‖(strength i j:ℂ)*(-16*I/(π:ℂ))‖^2=rate i j:=by
    rw [norm_mul,norm_div,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,div_pow,sq_abs,sq_abs];unfold rate;ring
  rw [he] at h;apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs];ring

theorem opposite_clock (i j:ℕ)(s:ℝ):transition i j (-s)=conj (transition i j s):=by
  rw [time_integral,time_integral,←integral_conj];apply setIntegral_congr_fun measurableSet_Ioi;intro k _
  dsimp only;rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj];congr 2
  simp [map_mul,Complex.conj_I]

theorem past_mode_probability (i j:ℕ):Tendsto (fun s:ℝ=>s^6*‖transition i j s‖^2) atBot (𝓝 (rate i j)):=by
  apply ((mode_probability i j).comp tendsto_neg_atBot_atTop).congr';filter_upwards [] with s
  change (-s)^6*‖transition i j (-s)‖^2=_;rw [opposite_clock,Complex.norm_conj];ring

theorem positive_rate (i j:ℕ):0<rate i j:=by
  unfold rate strength;positivity [threshold_positive i,threshold_positive j,pi_pos]

end
end LQG.Phenomenology.ClockReturn.Site
#print axioms LQG.Phenomenology.ClockReturn.Site.spectral_matrix
#print axioms LQG.Phenomenology.ClockReturn.Site.mode_probability
#print axioms LQG.Phenomenology.ClockReturn.Site.past_mode_probability
