import LQG.Continuum.WilsonGroup
/-! The bare measure off the balanced fugacity. The two cutoff parities
must be kept separate; on each subsequence all normalized radial moments
have a finite, explicit two-center law. -/
noncomputable section
open Real Filter
open scoped Topology
namespace LQG.Continuum.MatrixClass
open Angular CenterResidue HanFace

private theorem step_dom {q:ℝ} (hq:0≤q) (f g:Triple) (h:∀ r,|f r|≤g r) (r:Fin 3) :
    |step q f r|≤ step q g r := by
  unfold step
  rw [abs_div,abs_of_pos (by positivity : 0<1+q+q^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ha:=abs_le.mp (h r)
  have hb:=abs_le.mp (h (r+1))
  have hc:=abs_le.mp (h (r+2))
  rw [abs_le]
  constructor
  · nlinarith only [ha.1,mul_le_mul_of_nonneg_left hb.1 hq,mul_le_mul_of_nonneg_left hc.1 (sq_nonneg q)]
  · nlinarith only [ha.2,mul_le_mul_of_nonneg_left hb.2 hq,mul_le_mul_of_nonneg_left hc.2 (sq_nonneg q)]

theorem parity_weight_guard {t:ℝ} (ht:t∈band) : |eta t|<1 := by
  have ht1:1<t:=by have h:=ht.1;unfold lowerT at h;linarith
  have htp:0≤t:=by linarith
  have hf (r:Fin 3): |probe true t r|≤probe false t r := by
    fin_cases r <;> simp [probe,Fin.reduceFinMk,abs_of_nonneg htp,abs_of_nonneg (inv_nonneg.mpr htp)]
  have hp (n:ℕ) : ∀r,|packet true t n r|≤packet false t n r := by
    induction n with
    | zero=>exact step_dom (rel_nonneg htp 5) _ _ (step_dom (rel_nonneg htp 2) _ _ hf)
    | succ n ih=>exact step_dom (rel_nonneg htp _) _ _ ih
  have hlim:=le_of_tendsto_of_tendsto (converge_modes true ht 0).abs (converge_modes false ht 0)
    (Eventually.of_forall fun n=>hp n 0)
  have hu:0<allMean false t 0:=by linarith [denominator_lower ht]
  have hm:|allMean true t 0/allMean false t 0|≤1 := by
    rw [abs_div,abs_of_pos hu];exact (div_le_one hu).2 hlim
  have h3:=one_lt_pow₀ ht1 (show (3:ℕ)≠0 by decide)
  have hs:0<(t^3-1)/(t^3+1):=div_pos (by linarith) (by linarith)
  have hs':(t^3-1)/(t^3+1)<1:=(div_lt_one (by linarith)).2 (by linarith)
  unfold eta;rw [abs_mul,abs_of_pos hs]
  exact (mul_le_of_le_one_right hs.le hm).trans_lt hs'

def parityCut (p n:ℕ) := 2*n+p
def fluxSign (p:ℕ) : ℝ := (-1)^p

theorem cut_cofinal (p:ℕ) : Tendsto (parityCut p) atTop atTop := by
  apply tendsto_atTop.2;intro a
  exact (eventually_ge_atTop a).mono (fun n hn=>by unfold parityCut;omega)

theorem cut_sign (p n:ℕ):(-1:ℝ)^(parityCut p n)=fluxSign p := by
  simp [parityCut,fluxSign,pow_add,pow_mul]

theorem parity_moment {t:ℝ} (ht:t∈band) (p j:ℕ) {g:ℝ→ℝ} (hg:Continuous g) :
    Tendsto (fun n:ℕ=>((parityCut p n:ℕ):ℝ)^j*scale (parityCut p n)*
      classMean (t^3/4) (powerTest j g) (parityCut p n)) atTop
      (𝓝 (sqrt (2/Real.pi)*(radialCoeff j*(g 1+fluxSign p*eta t*g (-1))))) := by
  let l:=t^3/4
  let E:=fun b n=>((parityCut p n:ℕ):ℝ)^j*scale (parityCut p n)*hemi l b (powerTest j g) (parityCut p n)
  have hp : Tendsto (E false) atTop (𝓝 (g 1*radialMoment j)) := by
    simpa only [E,Function.comp_def,demodSign,centerLimit,orient,Bool.false_eq_true,ite_false,one_mul,l]
      using (hemi_moment ht false hg j).comp (cut_cofinal p)
  have hm : Tendsto (fun n=>fluxSign p * E true n) atTop (𝓝 (eta t*g (-1)*radialMoment j)) := by
    simpa only [E,Function.comp_def,demodSign,centerLimit,orient,ite_true,cut_sign,l]
      using (hemi_moment ht true hg j).comp (cut_cofinal p)
  have hs:fluxSign p*fluxSign p=1 := by
    simp only [fluxSign,←mul_pow];norm_num
  have hm':Tendsto (E true) atTop (𝓝 (fluxSign p*(eta t*g (-1)*radialMoment j))) := by
    simpa only [←mul_assoc,hs,one_mul] using hm.const_mul (fluxSign p)
  have h:=(hp.add hm').const_mul (2/Real.pi)
  have c:(2/Real.pi)*(g 1*radialMoment j+fluxSign p*(eta t*g (-1)*radialMoment j))=
      sqrt (2/Real.pi)*(radialCoeff j*(g 1+fluxSign p*eta t*g (-1))) := by
    rw [radialMoment_coeff,←gaussian_haar_constant];ring
  rw [c] at h
  have hc:Continuous (powerTest j g):=by unfold powerTest;fun_prop
  apply h.congr;intro n
  rw [circle_split _ hc];dsimp [E,l];ring

theorem parity_positive {t:ℝ} (ht:t∈band) (p:ℕ) : 0<1+fluxSign p*eta t := by
  have ha : |fluxSign p*eta t|<1 := by simpa [fluxSign,abs_mul,abs_pow] using parity_weight_guard ht
  linarith [(abs_lt.mp ha).1]

theorem normalized_parity_moment {t:ℝ} (ht:t∈band) (p j:ℕ) {g:ℝ→ℝ} (hg:Continuous g) :
    Tendsto (fun n:ℕ=>((parityCut p n:ℕ):ℝ)^j*expectation (t^3/4) (parityCut p n) (powerTest j g))
      atTop (𝓝 (radialCoeff j*(g 1+fluxSign p*eta t*g (-1))/(1+fluxSign p*eta t))) := by
  let c:=sqrt (2/Real.pi)
  have hc:0<c:=by dsimp [c];positivity
  have ep:powerTest 0 (fun _=>1)=fun _=>1:=funext fun x=>by simp [powerTest]
  have hd:=parity_moment (g:=fun _=>1) ht p 0 continuous_const
  simp only [ep,pow_zero,one_mul,radialCoeff,mul_one] at hd
  have hr:=(parity_moment ht p j hg).div hd (mul_pos hc (parity_positive ht p)).ne'
  rw [mul_div_mul_left _ _ hc.ne'] at hr
  apply hr.congr'
  filter_upwards [hd.eventually_ne (mul_pos hc (parity_positive ht p)).ne'] with n hn
  have hs:=left_ne_zero_of_mul hn
  change _^j*scale _*classMean _ _ _/(scale _*classMean _ _ _)=_^j*(_/_)
  rw [mul_assoc,mul_div_assoc,mul_div_mul_left _ _ hs]
#print axioms parity_weight_guard
#print axioms normalized_parity_moment
end LQG.Continuum.MatrixClass
