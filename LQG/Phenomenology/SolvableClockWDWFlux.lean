import LQG.Phenomenology.SolvableClockWDWStandingWave

/-! # Continuum-normalized Wheeler–DeWitt incident/reflected flux
After restoring the *actual* normalized spectral measure w(k)dk, the
standing-wave amplitude is √(2/π) at every k>0. The incoming and outgoing
log-volume plane-wave coefficients thus have exactly equal nonzero modulus
1/√(2π). This uses both quantum spectral normalization and Euler reflection,
and is stronger than formally calling an arbitrary phase unitary. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.DensityWeyl LQG.Phenomenology.SpectralDomain Real Complex Filter
open scoped Topology ComplexConjugate
noncomputable section

def gphase(k:ℝ):ℂ:=Complex.Gamma (1-I*(k:ℂ))
def traveling(k:ℝ):ℂ:=(4*k/(π*Real.sqrt (firstWeight k)):ℝ)*gphase k

theorem gamma_flux {k:ℝ}(hk:0<k):‖gphase k‖^2=π*k/Real.sinh (π*k):=by
  let z:=I*(k:ℂ);have hz:z≠0:=mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk.ne')
  have s:0<Real.sinh (π*k):=Real.sinh_pos_iff.mpr (mul_pos pi_pos hk)
  have f:=congrArg norm (Gamma_mul_Gamma_one_sub z)
  have sn:Complex.sin ((π:ℂ)*z)=(Real.sinh (π*k):ℂ)*I:=by
    rw [show (π:ℂ)*z=((π*k:ℝ):ℂ)*I by unfold z;push_cast;ring,Complex.sin_mul_I,Complex.ofReal_sinh]
  rw [norm_mul,norm_div,sn,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s] at f
  change ‖Gamma z‖*‖gphase k‖=_ at f
  have h:‖gphase k‖=k*‖Gamma z‖:=by
    have t:1-z= -z+1:=by ring
    have c:conj z= -z:=by unfold z;simp
    have e:gphase k=(-z)*conj (Gamma z):=by change Gamma (1-z)=_;rw [t,Gamma_add_one _ (neg_ne_zero.mpr hz),←c,Gamma_conj]
    rw [e,norm_mul,norm_neg,norm_conj];unfold z;rw [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  calc ‖gphase k‖^2= k*(‖Gamma z‖*‖gphase k‖):=by rw [h];ring
       _=_:=by rw [f];ring

theorem fixed_flux {k:ℝ}(hk:0<k):‖traveling k‖=Real.sqrt (2/π):=by
  have w:=Quadrature.weight_pos hk
  have h:=gamma_flux hk
  have s:0<Real.sinh (π*k):=Real.sinh_pos_iff.mpr (mul_pos pi_pos hk)
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),traveling,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,h,div_pow];simp only [mul_pow,Real.sq_sqrt w.le]
  unfold firstWeight;field_simp [pi_ne_zero,s.ne',hk.ne'];ring

theorem normalized_standing_wave {k:ℝ}(hk:0<k):
    Tendsto (fun n=>siteWeight n*Real.sqrt (firstWeight k)*(statePoly n).eval (k^2)-
      (branch (centerTime n) k*traveling k).im) atTop (𝓝 0):=by
  let T:=4*k/(π*Real.sqrt (firstWeight k))
  have w:=Quadrature.weight_pos hk;have r:=Real.sqrt_pos.mpr w
  have h:((π/4)*kgWeight k)*T=Real.sqrt (firstWeight k):=by
    unfold T kgWeight;field_simp [pi_ne_zero,hk.ne',r.ne'];linear_combination -(Real.sq_sqrt w.le)
  have H:=(standing_wave hk).const_mul T;rw [mul_zero] at H
  apply H.congr;intro n
  unfold spectralRow traveling
  change T*(_-_)=_-(branch _ k*((T:ℂ)*gphase k)).im
  have E(z:ℂ):((T:ℂ)*z).im=T*z.im:=by simp [Complex.mul_im]
  rw [show branch (centerTime n) k*((T:ℂ)*gphase k)=(T:ℂ)*(branch (centerTime n) k*gphase k) by ring,E]
  unfold gphase;linear_combination siteWeight n*(statePoly n).eval (k^2)*h

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.normalized_standing_wave
#print axioms LQG.Phenomenology.ClockReturn.WDW.fixed_flux
