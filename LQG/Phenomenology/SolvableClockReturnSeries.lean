import LQG.Phenomenology.SolvableClockLaplace

/-! # Actual proper scalar-clock return amplitude at all real clock separations
s=√(12πG)(φ−φ₀). The normalized |ν|=4λ state returns with amplitude
A(s)=96 Σₙ[(2n+1)π−is]⁻⁴. The spectral integral is primary; absolute
summability of integrated channel norms justifies interchanging the
positive-k integral with the expansion of 1/sinh(πk). -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def oddTerm (n:ℕ):ℝ:=1/(2*(n:ℝ)+1)^4
def ladder (n:ℕ):ℝ:=π*(2*(n:ℝ)+1)
def frequency (n:ℕ)(s:ℝ):ℂ:=(ladder n:ℂ)-I*(s:ℂ)
def clockAmp (s:ℝ):ℂ:=(16:ℂ)*∫k in Ioi (0:ℝ),((firstWeight k:ℂ)/16)*Complex.exp (I*(s:ℂ)*k)
def kernelTerm (s:ℝ)(n:ℕ):ℂ:=1/frequency n s^4

theorem ladder_pos (n:ℕ):0<ladder n:=by unfold ladder;positivity [pi_pos]
theorem freq_re (n:ℕ)(s:ℝ):(frequency n s).re=ladder n:=by simp [frequency,Complex.sub_re,Complex.mul_re]
theorem odd_sum:HasSum oddTerm (π^4/96):=by
  let f:=fun n:ℕ=>(1:ℝ)/(n:ℝ)^4
  have he:HasSum (fun n:ℕ=>f (2*n)) ((π^4/90)/16):=by
    rw [show (π^4/90)/16=(1/16)*(π^4/90) by ring]
    apply (hasSum_zeta_four.mul_left (1/16)).congr_fun;intro n;unfold f;push_cast;ring
  have ho:Summable (fun n:ℕ=>f (2*n+1)):=hasSum_zeta_four.summable.comp_injective (show Function.Injective (fun n:ℕ=>2*n+1) by intro a b h;change 2*a+1=2*b+1 at h;omega)
  have H:=he.even_add_odd ho.hasSum
  have hh:=H.unique (show HasSum f (π^4/90) from hasSum_zeta_four)
  have ht:(∑'n:ℕ,f (2*n+1))=π^4/96:=by linarith
  rw [←ht];apply ho.hasSum.congr_fun;intro n;simp [f,oddTerm]

theorem exp_ladder {k:ℝ}(hk:0<k)(s:ℝ):HasSum (fun n:ℕ=>laplace 3 (frequency n s) k)
    (((firstWeight k:ℂ)/16)*Complex.exp (I*(s:ℂ)*k)):=by
  let t:=π*k;let q:=Real.exp (-t)
  have ht:0<t:=mul_pos pi_pos hk
  have hq:0<q:=Real.exp_pos _
  have hq':q<1:= (Real.exp_lt_one_iff).mpr (neg_neg_of_pos ht)
  have hq2:‖((q^2:ℝ):ℂ)‖<1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];nlinarith [mul_pos (sub_pos.mpr hq') (show 0<1+q by positivity)]
  let h:=((k:ℂ)^3*(q:ℂ))*Complex.exp (I*(s:ℂ)*k)
  have hseries:HasSum (fun n:ℕ=>h*((q^2:ℝ):ℂ)^n) (h*(1-((q^2:ℝ):ℂ))⁻¹):=(hasSum_geometric_of_norm_lt_one hq2).mul_left h
  have term (n:ℕ):laplace 3 (frequency n s) k=h*((q^2:ℝ):ℂ)^n:=by
    have e:-(frequency n s)*(k:ℂ) = I*s*k+(-(t:ℂ))+(n:ℂ)*(-(t:ℂ)+(-(t:ℂ))):=by unfold frequency ladder t;push_cast;ring
    rw [laplace,e,Complex.exp_add,Complex.exp_add,Complex.exp_natCast_mul,Complex.exp_add,←Complex.ofReal_neg,←Complex.ofReal_exp]
    unfold h q;push_cast;ring
  have hqt:q*Real.exp t=1:=by unfold q;rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hr:Real.sinh t=(1-q^2)/(2*q):=by
    rw [Real.sinh_eq];change (Real.exp t-q)/2=_;field_simp [hq.ne'];nlinarith [hqt]
  have hsq:1-q^2≠0:=by nlinarith [mul_pos (sub_pos.mpr hq') (show 0<1+q by positivity)]
  have cf:firstWeight k/16=k^3*q/(1-q^2):=by unfold firstWeight;change 8*k^3/Real.sinh t/16=_;rw [hr];field_simp [hq.ne',hsq];ring
  have H:(firstWeight k:ℂ)/16=(k:ℂ)^3*(q:ℂ)/(1-(q:ℂ)^2):=by exact_mod_cast cf
  rw [H,show (k:ℂ)^3*↑q/(1-(q:ℂ)^2)*Complex.exp (I*↑s*↑k)=h*(1-((q^2:ℝ):ℂ))⁻¹ by unfold h;push_cast;ring]
  exact hseries.congr_fun term

theorem norm_channel (s:ℝ)(n:ℕ):(∫k in Ioi 0,‖laplace 3 (frequency n s) k‖)=6*oddTerm n/π^4:=by
  have hin:(∫k in Ioi (0:ℝ),laplace 3 (ladder n) k)=6/(ladder n:ℂ)^4:=by simpa [show (3:ℕ).factorial=6 by decide] using laplace_moment 3 (a:=(ladder n:ℝ)) (ladder_pos n)
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal (μ:=volume.restrict (Ioi (0:ℝ))) (f:=fun k=>‖laplace 3 (frequency n s) k‖)]
  calc _=∫k in Ioi 0,laplace 3 (ladder n) k:=by
          apply setIntegral_congr_fun measurableSet_Ioi;intro k hk
          dsimp only;rw [laplace_norm _ _ hk.le,freq_re];unfold laplace;push_cast;ring
       _=_:=by rw [hin];unfold ladder oddTerm;push_cast;rw [mul_pow,div_mul_eq_div_div];ring

theorem clock_series (s:ℝ):clockAmp s=96*∑'n:ℕ,kernelTerm s n:=by
  have hf (n:ℕ):0<(frequency n s).re:=(freq_re n s).symm ▸ ladder_pos n
  have hn:Summable (fun n:ℕ=>∫k in Ioi (0:ℝ),‖laplace 3 (frequency n s) k‖):=by
    simp_rw [norm_channel];exact (odd_sum.summable.mul_left 6).div_const _
  have H:=integral_tsum_of_summable_integral_norm (fun n=>laplace_integrable 3 (hf n)) hn
  have he:(∫k in Ioi (0:ℝ),(∑'n:ℕ,laplace 3 (frequency n s) k))=∫k in Ioi (0:ℝ),((firstWeight k:ℂ)/16)*Complex.exp (I*(s:ℂ)*k):=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro k hk;exact (exp_ladder hk s).tsum_eq
  unfold clockAmp;rw [←he,←H]
  have ht (n:ℕ):(∫k in Ioi (0:ℝ),laplace 3 (frequency n s) k)=6*kernelTerm s n:=by
    rw [laplace_moment 3 (hf n)];norm_num [kernelTerm];ring
  simp_rw [ht];rw [tsum_mul_left];ring

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.clock_series
