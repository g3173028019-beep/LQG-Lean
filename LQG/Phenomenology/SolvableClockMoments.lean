import LQG.Phenomenology.SolvableClockLargeTime

/-! # Unbounded scalar-momentum insertions on the minimal-volume preparation
Craig's exact w(k) is not replaced by a model weight here. Multiplying by
kᵐ gives the spectral clock moments; exponential decay justifies keeping
the actual oscillatory integrand even for arbitrarily high m. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

def inserted (m:ℕ)(s k:ℝ):ℂ:=(k:ℂ)^m*(firstWeight k:ℂ)*Complex.exp (I*(s:ℂ)*k)
def momentAmp (m:ℕ)(s:ℝ):ℂ:=∫k in Ioi (0:ℝ),inserted m s k
def momentPole (m:ℕ)(s:ℝ)(n:ℕ):ℂ:=(frequency n s ^(m+4))⁻¹

theorem weighted_ladder (m:ℕ){k:ℝ}(hk:0<k)(s:ℝ):
    HasSum (fun n:ℕ=>laplace (m+3) (frequency n s) k) (inserted m s k/16):=by
  have H:=(exp_ladder hk s).mul_left ((k:ℂ)^m)
  rw [show inserted m s k/16=(k:ℂ)^m*(((firstWeight k:ℂ)/16)*Complex.exp (I*(s:ℂ)*k)) by unfold inserted;ring]
  exact H.congr_fun (fun n=>by unfold laplace;rw [pow_add];ring)

theorem channel_norm_family (m:ℕ)(s:ℝ)(n:ℕ):
    (∫k in Ioi 0,‖laplace (m+3) (frequency n s) k‖)=((m+3).factorial:ℝ)/(ladder n)^(m+4):=by
  have h:=laplace_moment (m+3) (a:=(ladder n:ℝ)) (ladder_pos n)
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal (μ:=volume.restrict (Ioi (0:ℝ))) (f:=fun k=>‖laplace (m+3) (frequency n s) k‖)]
  calc _=∫k in Ioi 0,laplace (m+3) (ladder n) k:=by
          apply setIntegral_congr_fun measurableSet_Ioi;intro k hk
          dsimp only;rw [laplace_norm _ _ hk.le,freq_re];unfold laplace;push_cast;ring
       _=_:=by rw [h];push_cast;rfl

theorem integrable_channels (m:ℕ)(s:ℝ):
    Summable (fun n:ℕ=>∫k in Ioi (0:ℝ),‖laplace (m+3) (frequency n s) k‖):=by
  have H:=((odd_sum.summable.div_const (π^4)).mul_left ((m+3).factorial:ℝ))
  apply H.of_nonneg_of_le
  · intro n;positivity
  · intro n;rw [channel_norm_family]
    have h1:1≤ladder n:=by unfold ladder;have hπ:=Real.two_le_pi;have hn:=Nat.cast_nonneg (α:=ℝ) n;nlinarith [mul_nonneg (le_of_lt pi_pos) hn]
    calc _ ≤ ((m+3).factorial:ℝ)/ladder n^4 := div_le_div_of_nonneg_left (by positivity) (by positivity [ladder_pos n]) (pow_le_pow_right₀ h1 (by omega))
         _ = ((m+3).factorial:ℝ)*(oddTerm n/π^4) := by unfold ladder oddTerm;rw [mul_pow,mul_comm (π^4),div_mul_eq_div_div];ring

theorem inserted_integrable (m:ℕ)(s:ℝ):IntegrableOn (inserted m s) (Ioi 0):=by
  let a:ℝ:=π/2
  have ha:0<a:=by dsimp [a];positivity
  let c:=16/π
  have hc:0<c:=by dsimp [c];positivity
  have hi:IntegrableOn (fun k:ℝ=>c*‖laplace (m+2) (a:ℂ) k‖) (Ioi 0):=
    (laplace_integrable (m+2) (a:=(a:ℂ)) ha).norm.const_mul c
  apply hi.mono' (by unfold inserted firstWeight;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk':0<k:=hk
  let t:=a*k
  have ht:0<t:=mul_pos ha hk'
  have hπ:π*k=2*t:=by dsimp [t,a];ring
  have he:Real.exp t/2≤Real.cosh t:=by rw [Real.cosh_eq];linarith [Real.exp_pos (-t)]
  have hsh:t*Real.exp t≤Real.sinh (π*k):=by
    rw [hπ,Real.sinh_two_mul]
    nlinarith [mul_le_mul (Real.self_le_sinh_iff.mpr ht.le) he (by positivity) (Real.sinh_nonneg_iff.mpr ht.le)]
  have hp:0<Real.sinh (π*k):=Real.sinh_pos_iff.mpr (mul_pos pi_pos hk')
  have w: firstWeight k ≤ c*k^2*Real.exp (-t):=by
    unfold firstWeight;rw [div_le_iff₀ hp,Real.exp_neg]
    calc 8*k^3 = (c*k^2*(Real.exp t)⁻¹)*(t*Real.exp t) := by dsimp [c,t,a];field_simp [pi_ne_zero,(Real.exp_pos _).ne'];ring
         _ ≤ _ := by gcongr
  unfold inserted
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk',Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤firstWeight k by unfold firstWeight;positivity),Complex.norm_exp]
  have iz:(I*(s:ℂ)*k).re=0:=by simp [Complex.mul_re,Complex.mul_im]
  rw [iz,Real.exp_zero,mul_one,laplace_norm (m+2) _ hk'.le,pow_add]
  change k^m*firstWeight k≤c*(k^m*k^2*Real.exp (-a*k))
  rw [show -a*k= -t by dsimp [t];ring]
  calc _ ≤ k^m*(c*k^2*Real.exp (-t)) := mul_le_mul_of_nonneg_left w (by positivity)
       _ = _ := by ring

theorem moment_expansion (m:ℕ)(s:ℝ):
    momentAmp m s=(16*(m+3).factorial:ℂ)*(∑'n:ℕ,momentPole m s n):=by
  have hf (n:ℕ):0<(frequency n s).re:=(freq_re n s).symm ▸ ladder_pos n
  have h:=integral_tsum_of_summable_integral_norm (fun n=>laplace_integrable (m+3) (hf n)) (integrable_channels m s)
  have he:(∫k in Ioi (0:ℝ),(∑'n:ℕ,laplace (m+3) (frequency n s) k))=(momentAmp m s)/16:=by
    unfold momentAmp;rw [←integral_div];apply setIntegral_congr_fun measurableSet_Ioi
    intro k hk;exact (weighted_ladder m hk s).tsum_eq
  rw [he] at h
  have ht (n:ℕ):(∫k in Ioi (0:ℝ),laplace (m+3) (frequency n s) k)=((m+3).factorial:ℂ)*momentPole m s n:=by
    rw [laplace_moment (m+3) (hf n)];unfold momentPole;rw [div_eq_mul_inv]
  simp_rw [ht,tsum_mul_left] at h;linear_combination -16*h

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.inserted_integrable
#print axioms LQG.Phenomenology.ClockReturn.moment_expansion
