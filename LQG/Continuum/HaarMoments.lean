import LQG.Continuum.PhysicalDelta
/-! The critical window integrated with genuine m(1−x²) insertions, x the
group half-trace. These resolve the first smooth-holonomy correction that
is invisible in weak convergence to δ alone. All integer moments are kept,
not the claimed continuum YM beta function. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology BigOperators
namespace LQG.Continuum.Angular
open CenterResidue

def powerTest (j:ℕ) (g:ℝ→ℝ) (x:ℝ) := (1-x^2)^j*g x
def radialMoment (j:ℕ) := ∫ y in Ioi (0:ℝ), y^(2*j+2)*exp (-y^2/2)
def insertProfile (l:ℝ) (b:Bool) (g:ℝ→ℝ) (j m:ℕ) (y:ℝ) :=
  sectorProfile l b g m y*(y*sinc (y/sqrt m))^(2*j)

theorem moment_point {t:ℝ} (ht:t∈band) (b:Bool) {g:ℝ→ℝ} (hg:Continuous g) (j:ℕ) (y:ℝ) :
    Tendsto (fun m=>insertProfile (t^3/4) b g j m y) atTop
      (𝓝 ((centerLimit b t*g (orient b 1))*(y^(2*j+2)*exp (-y^2/2)))) := by
  have h := sector_point ht b hg y
  have hs : Tendsto (fun m:ℕ=>y*sinc (y/sqrt m)) atTop (𝓝 y) := by
    simpa [Function.comp_def] using ((continuous_sinc.continuousAt.tendsto.comp (rad_tendsto_zero y)).const_mul y)
  have hh:=h.mul (hs.pow (2*j))
  have he : (centerLimit b t*g (orient b 1)*(y^2*exp (-y^2/2)))*y^(2*j) =
      (centerLimit b t*g (orient b 1))*(y^(2*j+2)*exp (-y^2/2)) := by rw [pow_add];ring
  rw [he] at hh;exact hh

theorem finite_insert {m:ℕ} (hm:1≤m) (l:ℝ) (b:Bool) (g:ℝ→ℝ) (j:ℕ) (y:ℝ) :
    insertProfile l b g j m y=(m:ℝ)^j*sectorProfile l b (powerTest j g) m y := by
  have hm0 : 0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hy : (y*sinc (y/sqrt m))^2=(m:ℝ)*(1-(orient b (cos (y/sqrt m)))^2) := by
    have hJ : y*sinc (y/sqrt m)=sqrt m*sin (y/sqrt m) := by
      by_cases h:y=0
      · simp [h]
      · rw [sinc_of_ne_zero (div_ne_zero h (sqrt_pos.mpr hm0).ne')];field_simp [(sqrt_pos.mpr hm0).ne']
    rw [hJ,mul_pow,sq_sqrt hm0.le]
    cases b <;> simp [orient,Real.sin_sq]
  unfold insertProfile sectorProfile
  by_cases h:y∈Iic (edge m)
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,pow_mul,hy,mul_pow]
    unfold rawProfile powerTest;ring
  · simp [Set.indicator_of_notMem h]

theorem insert_sector_limit {t:ℝ} (ht:t∈band) (b:Bool) {g:ℝ→ℝ} (hg:Continuous g) (j:ℕ) :
    Tendsto (fun m:ℕ=>∫y in Ioi (0:ℝ), insertProfile (t^3/4) b g j m y) atTop
      (𝓝 ((centerLimit b t*g (orient b 1))*radialMoment j)) := by
  let l:=t^3/4
  obtain ⟨x,hx,hM⟩ := (isCompact_Icc (α:=ℝ) (a:= -1) (b:=1)).exists_isMaxOn
    (by exact ⟨0,by norm_num⟩) hg.abs.continuousOn
  let B:=|g x|
  let K:=momentBound*B
  let bound:=fun y:ℝ=>K*(y^(2*j+2)*exp (-coercivity*y^2))
  have hB : 0≤B := abs_nonneg _
  have hK : 0≤K := mul_nonneg momentBound_nonneg hB
  have hI : Integrable bound (volume.restrict (Ioi (0:ℝ))) := by
    have hi:=integrableOn_rpow_mul_exp_neg_mul_sq coerce_pos (show (-1:ℝ)<((2*j+2:ℕ):ℝ) by linarith [show (0:ℝ)≤((2*j+2:ℕ):ℝ) by positivity])
    simpa only [Real.rpow_natCast] using hi.const_mul K
  have hmeas (m:ℕ) : AEStronglyMeasurable (insertProfile l b g j m) (volume.restrict (Ioi 0)) := by
    apply ((raw_profile_cont hg l b m).aestronglyMeasurable.indicator measurableSet_Iic).mul
    exact (show Continuous (fun y:ℝ=>(y*sinc (y/sqrt m))^(2*j)) by fun_prop).aestronglyMeasurable
  have hbound (m:ℕ) (hm:1≤m) (y:ℝ) (hy:0<y) : ‖insertProfile l b g j m y‖≤bound y := by
    by_cases h : y≤edge m
    · have hσ : |demodSign b m|=1 := by cases b <;> simp [demodSign,abs_pow]
      have hT : |g (orient b (cos (y/sqrt m)))|≤B := by
        apply hM
        cases b <;> simp only [orient,ite_true,ite_false,Bool.false_eq_true,mem_Icc]
        · exact ⟨neg_one_le_cos _,cos_le_one _⟩
        · constructor <;> linarith [neg_one_le_cos (y/sqrt m),cos_le_one (y/sqrt m)]
      have hp:=gaussian_envelope ht hm b hy.le h
      have H:=mul_le_mul hp hT (abs_nonneg _) (mul_nonneg momentBound_nonneg (exp_pos _).le)
      have q:=abs_sinc_le_one (y/sqrt m)
      let a:=|height l m (orient b (cos (y/sqrt m)))|
      let d:=|g (orient b (cos (y/sqrt m)))|
      let s:=|sinc (y/sqrt m)|
      have h1:=mul_le_of_le_one_right (show 0≤a*d by exact mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_le_one₀ (abs_nonneg _) q (n:=2))
      have h2:=mul_le_of_le_one_right (show 0≤a*d*s^2 by apply mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)) (pow_le_one₀ (abs_nonneg _) q (n:=2*j))
      have HH:=mul_le_mul_of_nonneg_right (h2.trans (h1.trans H)) (pow_nonneg hy.le (2*j+2))
      rw [Real.norm_eq_abs,insertProfile,sectorProfile,Set.indicator_of_mem h,rawProfile]
      simp only [abs_mul,hσ,one_mul,abs_pow,abs_of_nonneg hy.le,mul_pow]
      unfold bound K;dsimp only [a,d,s] at HH;rw [pow_add] at HH ⊢;linarith only [HH]
    · rw [insertProfile,sectorProfile,Set.indicator_of_notMem h,zero_mul,norm_zero]
      exact mul_nonneg hK (mul_nonneg (pow_nonneg hy.le _) (exp_pos _).le)
  have hD:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) bound
    (Eventually.of_forall hmeas)
    ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>(ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun y hy=>hbound m hm y hy))) hI
    (Eventually.of_forall (fun y=>moment_point ht b hg j y))
  simpa [l,radialMoment,MeasureTheory.integral_const_mul] using hD

theorem hemi_moment {t:ℝ} (ht:t∈band) (b:Bool) {g:ℝ→ℝ} (hg:Continuous g) (j:ℕ) :
    Tendsto (fun m:ℕ=>demodSign b m*((m:ℝ)^j*scale m*hemi (t^3/4) b (powerTest j g) m)) atTop
      (𝓝 ((centerLimit b t*g (orient b 1))*radialMoment j)) := by
  apply (insert_sector_limit ht b hg j).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  simp_rw [finite_insert hm,MeasureTheory.integral_const_mul]
  rw [scaling_identity hm];ring
#print axioms finite_insert
#print axioms hemi_moment
end LQG.Continuum.Angular
