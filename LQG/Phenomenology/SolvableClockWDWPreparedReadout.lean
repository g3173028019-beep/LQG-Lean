import LQG.Phenomenology.SolvableClockWDWPreparedPacket

/-! # A normalized sLQC state with an exactly measurable expanding front
This is a unit vector in the original weighted positive-frequency Hilbert
space, not merely a hand-picked Wheeler–DeWitt density. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.SpectralDomain Real Complex Set MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace Topology Interval
noncomputable section

def prepDensity(a x:ℝ):ℝ:=(2*a^3/Real.pi)/(a^2+x^2)^2
def preparedKet {a:ℝ}(ha:0<a):Spe:=(prep_phys ha).toLp (prepared a)

theorem prep_mass {a:ℝ}(ha:0<a):
    (∫k in Ioi (0:ℝ),4*a^3*k^2*Real.exp (-(2*a)*k))=1:=by
  have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(2:ℝ)+1) (by norm_num) (show 0<2*a by positivity)
  norm_num [Real.rpow_ofNat,Real.Gamma_nat_eq_factorial,Nat.factorial] at H
  have g:Real.Gamma 3=2:=by simpa [Nat.factorial] using Real.Gamma_nat_eq_factorial 2
  try rw [g] at H
  calc _=(4*a^3)*(∫k in Ioi (0:ℝ),k^2*Real.exp (-(2*a*k))):=by
         rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro k _;simp only [neg_mul];ring
       _=1:=by rw [H];field_simp [ha.ne'];ring

theorem prep_unit {a:ℝ}(ha:0<a):‖preparedKet ha‖^2=1:=by
  have eq:inner ℂ (preparedKet ha) (preparedKet ha)=1:=by
    rw [L2.inner_def]
    calc _=∫k,((‖prepared a k‖^2:ℝ):ℂ) ∂physicalMeasure:=by
           apply integral_congr_ae;filter_upwards [(prep_phys ha).coeFn_toLp] with k hk
           rw [inner_self_eq_norm_sq_to_K,show preparedKet ha k=prepared a k from hk,Complex.ofReal_pow];rfl
         _=∫k in Ioi (0:ℝ),((4*a^3*k^2*Real.exp (-(2*a)*k):ℝ):ℂ):=by
           rw [weighted_integral];apply setIntegral_congr_fun measurableSet_Ioi;intro k hk
           dsimp only;rw [←Complex.ofReal_mul,prep_weight ha hk]
         _=1:=by rw [integral_complex_ofReal,prep_mass ha];norm_num
  rw [←@inner_self_eq_norm_sq ℂ,eq];rfl

theorem prepared_branch {a k:ℝ}(hk:0<k):
    backwardData (prepared a) k=(2*(prepScale a:ℂ)/(Real.pi:ℂ))*(k:ℂ)*(Real.exp (-a*k):ℂ):=by
  have h:conj (gphase k)≠0:=by simpa using nonzero_gamma hk
  unfold backwardData prepared
  field_simp [h,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring_nf <;> rw [I_sq] <;> ring

theorem prepared_envelope (a t:ℝ)(ha:0<a):
    waveEnvelope (backwardData (prepared a)) t=
      (2*(prepScale a:ℂ)/(Real.pi:ℂ))/((a:ℂ)-I*(t:ℂ))^2:=by
  let z:ℂ:=(a:ℂ)-I*(t:ℂ)
  have hz:0<z.re:=by simpa [z,Complex.mul_re] using ha
  rw [waveEnvelope]
  calc _=(2*(prepScale a:ℂ)/(Real.pi:ℂ))*(∫k in Ioi (0:ℝ),laplace 1 z k):=by
         rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro k hk
         dsimp only;rw [prepared_branch hk,laplace,branch,pow_one,show -z*(k:ℂ)=I*(t:ℂ)*(k:ℂ)+((-a*k:ℝ):ℂ) by dsimp [z];push_cast;ring,
           Complex.exp_add,Complex.ofReal_exp];ring
       _=_:=by rw [laplace_moment 1 hz];simp only [Nat.factorial_one,Nat.cast_one];ring

theorem prepared_radiance {a:ℝ}(ha:0<a)(t:ℝ):
    ‖waveEnvelope (backwardData (prepared a)) t‖^2=prepDensity a t:=by
  have z:‖(a:ℂ)-I*(t:ℂ)‖^2=a^2+t^2:=by rw [Complex.sq_norm,Complex.normSq_apply];simp [Complex.mul_re,Complex.mul_im];ring
  rw [prepared_envelope a t ha,norm_div,norm_div,norm_mul,norm_pow,div_pow,z,div_pow,mul_pow,
    Complex.norm_real,Real.norm_of_nonneg (prepScale_nonneg a),Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    show prepScale a^2=Real.pi*a^3/2 from Real.sq_sqrt (by positivity)]
  norm_num [prepDensity];field_simp [Real.pi_ne_zero];ring

theorem prepared_detector {a:ℝ}(ha:Real.pi/2<a){l r:ℝ}(h:l≤r):
    Tendsto (fun τ:ℝ=>sharpDetector (prepared a) τ τ l r) atTop (𝓝 (∫x in l..r,prepDensity a x)):=by
  have P:= (sharp_window_limit (prepared_input ha) h).1
  have aa:0<a:=by linarith only [ha,Real.pi_pos]
  simpa only [prepared_radiance aa,prepDensity,even_two.neg_pow] using P

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.prep_unit
#print axioms LQG.Phenomenology.ClockReturn.WDW.prepared_detector
