import LQG.Continuum.DressedHeat
/-! Center selection by *two* Wilson-probe insertions, independent of a
fine-tuned fugacity. For every t in the certified band, a double zero of the
insertion at -I removes its contribution through first radial order.
This is a different face observable, not a change to the bare dynamics. -/
noncomputable section
open MeasureTheory Real Polynomial Filter
open scoped Topology
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph Angular CenterResidue HanFace

theorem suppressed_moment {t:ℝ} (ht:t∈band) (j:ℕ) {g:ℝ→ℝ} (hg:Continuous g) (hn:g (-1)=0) :
    Tendsto (fun m:ℕ=>(m:ℝ)^j*scale m*classMean (t^3/4) (powerTest j g) m) atTop
      (𝓝 (sqrt (2/Real.pi)*(radialCoeff j*g 1))) := by
  let l:=t^3/4
  let R:=radialMoment j
  have hp : Tendsto (fun m:ℕ=>(m:ℝ)^j*scale m*hemi l false (powerTest j g) m) atTop (𝓝 (g 1*R)) := by
    simpa [demodSign,centerLimit,orient,l,R] using hemi_moment ht false hg j
  have hminus : Tendsto (fun m:ℕ=>(m:ℝ)^j*scale m*hemi l true (powerTest j g) m) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa [demodSign,centerLimit,orient,l,hn,abs_mul,abs_pow,Real.norm_eq_abs] using (hemi_moment ht true hg j).abs
  have h:=(hp.add hminus).const_mul (2/Real.pi)
  have c:(2/Real.pi)*(g 1*R+0)=sqrt (2/Real.pi)*(radialCoeff j*g 1) := by
    dsimp [R];rw [radialMoment_coeff,←gaussian_haar_constant];ring
  rw [c] at h
  have hc:Continuous (powerTest j g) := by unfold powerTest;fun_prop
  apply h.congr;intro m;rw [circle_split _ hc];dsimp [l];ring

theorem window_mass {t:ℝ} (ht:t∈band) (w:ℝ[X]) (wn:w.eval (-1)=0) :
    Tendsto (fun m:ℕ=>scale m*classMean (t^3/4) w.eval m) atTop (𝓝 (sqrt (2/Real.pi)*w.eval 1)) := by
  have e : powerTest 0 w.eval=w.eval := funext fun x=>by simp [powerTest]
  simpa only [e,radialCoeff,pow_zero,one_mul] using suppressed_moment ht 0 w.continuous wn

def rawDressed (l:ℝ) (m:ℕ) (w:ℝ[X]) (k:ℕ) :=
  classMean l (w*charPoly k).eval m/classMean l w.eval m

theorem patch_polynomial (w p:ℝ[X]) (wp:w.eval 1=1) (wn:w.eval (-1)=0)
    (hd:w.derivative.eval (-1)=0) (h1:p.eval 1=1) :
    ∃ v:ℝ[X],w-w*p=(1-X^2)*v ∧ 2*v.eval 1=p.derivative.eval 1 ∧ v.eval (-1)=0 := by
  let q:=w*p-w
  have q1:q.eval 1=0 := by simp [q,h1]
  have qn:q.eval (-1)=0 := by simp [q,wn]
  obtain ⟨v,hv,he⟩:=complement q (qn.trans q1.symm)
  rw [q1,map_zero,zero_sub] at hv
  have v0 : w-w*p=(1-X^2)*v := by simpa only [q,neg_sub] using hv
  refine ⟨v,v0,?_,?_⟩
  · simpa [q,derivative_sub,derivative_mul,wp,h1] using he
  · have h:=congrArg (fun z:ℝ[X]=>z.derivative.eval (-1)) v0
    simp [derivative_sub,derivative_mul,derivative_pow,wn,hd] at h
    linarith

theorem double_zero_generator {t:ℝ} (ht:t∈band) (w:ℝ[X])
    (wp:w.eval 1=1) (wn:w.eval (-1)=0) (hd:w.derivative.eval (-1)=0) (k:ℕ) :
    Tendsto (fun m:ℕ=>(m:ℝ)*(1-rawDressed (t^3/4) m w k)) atTop (𝓝 ((cas k:ℝ)/2)) := by
  let l:=t^3/4
  obtain ⟨v,hv,vp,vn⟩:=patch_polynomial w (charPoly k) wp wn hd (charPoly_eval_one k)
  have hf : powerTest 1 v.eval = (w-w*charPoly k).eval := by
    funext x
    simpa [powerTest,pow_one] using (congrArg (fun z:ℝ[X]=>z.eval x) hv).symm
  have h:=suppressed_moment ht 1 v.continuous vn
  rw [hf] at h
  have hd0 : Tendsto (fun m:ℕ=>scale m*classMean l w.eval m) atTop (𝓝 (sqrt (2/Real.pi))) := by
    simpa only [l,wp,mul_one] using window_mass ht w wn
  have c : 0 < sqrt (2/Real.pi):=by positivity
  have hr:=h.div hd0 c.ne'
  have he : sqrt (2/Real.pi)*(radialCoeff 1*v.eval 1)/sqrt (2/Real.pi)=(cas k:ℝ)/2 := by
    rw [mul_div_cancel_left₀ _ c.ne']
    norm_num [radialCoeff]
    linarith [charPoly_deriv k]
  rw [he] at hr
  apply hr.congr'
  filter_upwards [hd0.eventually_ne c.ne'] with m hm
  have hs:=left_ne_zero_of_mul hm
  have hw:=right_ne_zero_of_mul hm
  change (m:ℝ)^1*scale m*classMean l (w-w*charPoly k).eval m/(scale m*classMean l w.eval m)=
    (m:ℝ)*(1-rawDressed l m w k)
  rw [classPoly_sub,pow_one]; unfold rawDressed;field_simp [hs,hw]

theorem double_zero_heat {t:ℝ} (ht:t∈band) (w:ℝ[X])
    (wp:w.eval 1=1) (wn:w.eval (-1)=0) (hd:w.derivative.eval (-1)=0) (k:ℕ) {s:ℝ} (hs:0 ≤ s) :
    Tendsto (fun m:ℕ=>rawDressed (t^3/4) m w k^⌊s*(m:ℝ)⌋₊) atTop (𝓝 (exp (-s*((cas k:ℝ)/2)))) := by
  have c : 0<sqrt (2/Real.pi):=by positivity
  have hden:=window_mass ht w wn
  have hnum:=window_mass ht (w*charPoly k) (by simp [wn])
  rw [wp,mul_one] at hden
  rw [show (w*charPoly k).eval 1=1 by simp [wp,charPoly_eval_one],mul_one] at hnum
  have h1:=hnum.div hden c.ne'
  rw [div_self c.ne'] at h1
  have hunit:Tendsto (fun m:ℕ=>rawDressed (t^3/4) m w k) atTop (𝓝 1) := by
    apply h1.congr'
    filter_upwards [hden.eventually_ne c.ne'] with m hm
    exact mul_div_mul_left (classMean (t^3/4) (w*charPoly k).eval m) (classMean (t^3/4) w.eval m) (left_ne_zero_of_mul hm)
  exact diffuse_power hunit (double_zero_generator ht w wp wn hd k) hs

theorem double_wilson_heat {t:ℝ} (ht:t∈band) (k:ℕ) {s:ℝ} (hs:0 ≤ s) :
    Tendsto (fun m:ℕ=>rawDressed (t^3/4) m (wilsonProbe^2) k ^ ⌊s*(m:ℝ)⌋₊) atTop
      (𝓝 (exp (-s*((cas k:ℝ)/2)))) := by
  apply double_zero_heat ht <;> simp [derivative_pow,probe_endpoints.1,probe_endpoints.2,hs]
#print axioms double_zero_generator
#print axioms double_wilson_heat
end LQG.Continuum.MatrixClass
