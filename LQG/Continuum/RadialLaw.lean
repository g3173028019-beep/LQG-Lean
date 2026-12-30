import LQG.Continuum.HaarMoments
/-! Moments of m(1−x²) in the full zero-boost tuned face. The actual signed
Haar law has limiting moment sequence 1,3,15,105,… of χ² with three degrees
of freedom. No positive finite-m probability interpretation is presumed. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace LQG.Continuum.Angular
open CenterResidue

def radialCoeff : ℕ→ℝ
  | 0 => 1
  | j+1 => (2*(j:ℝ)+3)*radialCoeff j

private theorem moment_formula (j:ℕ) :
    radialMoment j=(1/2:ℝ)^(-(2*(j:ℝ)+3)/2)*(1/2)*Gamma ((2*(j:ℝ)+3)/2) := by
  let k:=2*j+2
  have hk : -1<(k:ℝ) := by linarith [(Nat.cast_nonneg k : (0:ℝ)≤k)]
  have he : ((k:ℝ)+1)/2=(2*(j:ℝ)+3)/2 := by dsimp [k];push_cast;ring
  unfold radialMoment
  calc _ = ∫x in Ioi (0:ℝ), x^(k:ℝ)*exp (-(1/2:ℝ)*x^(2:ℝ)) := by
           apply setIntegral_congr_fun measurableSet_Ioi;intro y _
           change y^k*exp (-y^2/2)=y^(k:ℝ)*exp (-(1/2:ℝ)*y^(2:ℝ))
           rw [Real.rpow_natCast,Real.rpow_two];congr 2;ring
       _ = _ := by
           rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hk (by norm_num)]
           rw [he,show -((k:ℝ)+1)/2= -(2*(j:ℝ)+3)/2 by linarith only [he]]

theorem radialMoment_step (j:ℕ) : radialMoment (j+1)=(2*(j:ℝ)+3)*radialMoment j := by
  rw [moment_formula,moment_formula]
  push_cast
  let a:=(2*(j:ℝ)+3)/2
  have ha : a≠0 := by dsimp [a];positivity
  rw [show (2*((j:ℝ)+1)+3)/2=a+1 by dsimp [a];ring,Gamma_add_one ha]
  rw [show -(2*((j:ℝ)+1)+3)/2= -(2*(j:ℝ)+3)/2 + (-1) by ring,
    Real.rpow_add (by norm_num:(0:ℝ)<1/2),Real.rpow_neg_one]
  dsimp [a];ring

theorem radialMoment_coeff (j:ℕ) : radialMoment j=radialCoeff j*radialMass := by
  induction j with
  | zero=>simp [radialMoment,radialCoeff,radialMass]
  | succ j ih =>rw [radialMoment_step,radialCoeff,ih,mul_assoc]

theorem balanced_moment_mass {t:ℝ} (ht:t∈band) (hz:eta t=0) (j:ℕ) {g:ℝ→ℝ} (hg:Continuous g) :
    Tendsto (fun m:ℕ=>(m:ℝ)^j*scale m*classMean (t^3/4) (powerTest j g) m) atTop
      (𝓝 (sqrt (2/Real.pi)*(radialCoeff j*g 1))) := by
  let l:=t^3/4
  let R:=radialMoment j
  have hp : Tendsto (fun m:ℕ=>(m:ℝ)^j*scale m*hemi l false (powerTest j g) m) atTop (𝓝 (g 1*R)) := by
    simpa [demodSign,centerLimit,orient,l,R] using hemi_moment ht false hg j
  have hm:= (hemi_moment ht true hg j).abs
  have hminus : Tendsto (fun m:ℕ=>(m:ℝ)^j*scale m*hemi l true (powerTest j g) m) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa [demodSign,centerLimit,hz,abs_mul,abs_pow,Real.norm_eq_abs] using hm
  have h:=(hp.add hminus).const_mul (2/Real.pi)
  have hconst : (2/Real.pi)*(g 1*R+0)=sqrt (2/Real.pi)*(radialCoeff j*g 1) := by
    dsimp [R];rw [radialMoment_coeff,←gaussian_haar_constant];ring
  rw [hconst] at h
  have hc:Continuous (powerTest j g) := by unfold powerTest;fun_prop
  apply h.congr;intro m;rw [circle_split _ hc];dsimp [l];ring

theorem balanced_radial_moments {t:ℝ} (ht:t∈band) (hz:eta t=0) (j:ℕ) {g:ℝ→ℝ} (hg:Continuous g) :
    Tendsto (fun m:ℕ=>(m:ℝ)^j*expectation (t^3/4) m (powerTest j g)) atTop
      (𝓝 (radialCoeff j*g 1)) := by
  let l:=t^3/4
  have hpos:0<sqrt (2/Real.pi):=by positivity
  have hd:Tendsto (fun m:ℕ=>scale m*classMean l (fun _=>1) m) atTop (𝓝 (sqrt (2/Real.pi))) := by
    simpa [l] using balanced_haar ht hz (g:=fun _=>1) continuous_const
  have h:=(balanced_moment_mass ht hz j hg).div hd hpos.ne'
  have he : sqrt (2/Real.pi)*(radialCoeff j*g 1)/sqrt (2/Real.pi)=radialCoeff j*g 1 := by field_simp [hpos.ne']
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have hs:scale m≠0 := pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (show 0<m by omega)))
  change (m:ℝ)^j*scale m*classMean l _ m/(scale m*classMean l _ m)= (m:ℝ)^j*(classMean l _ m/classMean l _ m)
  rw [mul_assoc,mul_div_assoc,mul_div_mul_left _ _ hs]
#print axioms radialMoment_step
#print axioms balanced_radial_moments
end LQG.Continuum.Angular
