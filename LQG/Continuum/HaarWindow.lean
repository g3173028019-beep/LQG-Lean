import LQG.Continuum.GlobalAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Dominated convergence after blowing up a full hemisphere with the actual
SU(2) Weyl density. A moving angular boundary is controlled by a global
integrable Gaussian, not by operating on a local Taylor series. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped BigOperators Topology
namespace LQG.Continuum.Angular
open HanFace CenterResidue

def edge (m:ℕ) := sqrt (m:ℝ)*(Real.pi/2)
def rawProfile (l:ℝ) (b:Bool) (g:ℝ→ℝ) (m:ℕ) (y:ℝ) :=
  demodSign b m*height l m (orient b (cos (y/sqrt m))) *
    g (orient b (cos (y/sqrt m))) * (sinc (y/sqrt m))^2 * y^2
def sectorProfile (l:ℝ) (b:Bool) (g:ℝ→ℝ) (m:ℕ) :=
  (Iic (edge m)).indicator (rawProfile l b g m)
def radialMass := ∫ y in Ioi (0:ℝ), y^2*exp (-y^2/2)

theorem raw_profile_cont {g:ℝ→ℝ} (hg:Continuous g) (l:ℝ) (b:Bool) (m:ℕ) :
    Continuous (rawProfile l b g m) := by
  unfold rawProfile height orient;cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true]
    <;> fun_prop

theorem rad_tendsto_zero (y:ℝ) :
    Tendsto (fun m:ℕ=>y/sqrt (m:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem sector_point {t:ℝ} (ht:t∈band) (b:Bool) {g:ℝ→ℝ} (hg:Continuous g) (y:ℝ) :
    Tendsto (fun m=>sectorProfile (t^3/4) b g m y) atTop
      (𝓝 ((centerLimit b t*g (orient b 1))*(y^2*exp (-y^2/2)))) := by
  have h:=local_gaussian ht b (2*y)
  have ha (m:ℕ) : rad (2*y) m=y/sqrt m := by unfold rad;ring
  have hE : -(2*y)^2/8= -y^2/2 := by ring
  simp_rw [ha,hE] at h
  have hθ := rad_tendsto_zero y
  have hcos:Tendsto (fun m:ℕ=>cos (y/sqrt m)) atTop (𝓝 1) := by simpa only [Function.comp_def,Real.cos_zero] using continuous_cos.continuousAt.tendsto.comp hθ
  have ho : Tendsto (fun m:ℕ=>orient b (cos (y/sqrt m))) atTop (𝓝 (orient b 1)) := by
    cases b <;> simp only [orient,ite_true,ite_false,Bool.false_eq_true];exact hcos;exact hcos.neg
  have hsi : Tendsto (fun m:ℕ=>(sinc (y/sqrt m))^2) atTop (𝓝 1) := by
    simpa using (continuous_sinc.continuousAt.tendsto.comp hθ).pow 2
  have hr:=((h.mul (hg.continuousAt.tendsto.comp ho)).mul hsi).mul_const (y^2)
  have he : Tendsto edge atTop atTop := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity:0<Real.pi/2)
  apply Tendsto.congr' ((he.eventually_ge_atTop y).mono (fun m hm=> (Set.indicator_of_mem hm _).symm))
  convert hr using 1 <;> first | rfl | ring

theorem sector_limit {t:ℝ} (ht:t∈band) (b:Bool) {g:ℝ→ℝ} (hg:Continuous g) :
    Tendsto (fun m=>∫ y in Ioi (0:ℝ),sectorProfile (t^3/4) b g m y) atTop
      (𝓝 ((centerLimit b t*g (orient b 1))*radialMass)) := by
  let l:=t^3/4
  obtain ⟨x,hx,hmax⟩ := (isCompact_Icc (α:=ℝ) (a:= -1) (b:=1)).exists_isMaxOn
    (by exact ⟨0,by norm_num⟩) hg.abs.continuousOn
  let B:=|g x|
  let K:=momentBound*B
  let bound:=fun y:ℝ=>K*(y^2*exp (-coercivity*y^2))
  have hK : 0≤K := mul_nonneg momentBound_nonneg (abs_nonneg _)
  have hnorm (y:ℝ) (m:ℕ) : |g (orient b (cos (y/sqrt m)))|≤B := by
    apply hmax
    cases b <;> simp only [orient,ite_true,ite_false,Bool.false_eq_true,mem_Icc]
    · exact ⟨neg_one_le_cos _,cos_le_one _⟩
    · constructor <;> linarith [neg_one_le_cos (y/sqrt m),cos_le_one (y/sqrt m)]
  have hI : Integrable bound (volume.restrict (Ioi (0:ℝ))) := by
    have hi:=integrableOn_rpow_mul_exp_neg_mul_sq coerce_pos (by norm_num:(-1:ℝ)<2)
    simpa [bound,Real.rpow_two] using hi.const_mul K
  have hB (m:ℕ) (hm:1≤m) (y:ℝ) (hy:0<y) : ‖sectorProfile l b g m y‖≤bound y := by
    by_cases h:y≤edge m
    · rw [sectorProfile,Set.indicator_of_mem h,Real.norm_eq_abs,rawProfile]
      have hh:=gaussian_envelope ht hm b hy.le h
      have hsign : |demodSign b m|=1 := by cases b <;> simp [demodSign,abs_pow]
      simp only [abs_mul,hsign,one_mul,abs_pow,abs_of_nonneg hy.le]
      have hi := pow_le_one₀ (abs_nonneg (sinc (y/sqrt m))) (abs_sinc_le_one _) (n:=2)
      have h1:=mul_le_mul hh (hnorm y m) (abs_nonneg _) (mul_nonneg momentBound_nonneg (exp_pos _).le)
      have h2:=mul_le_of_le_one_right (mul_nonneg (abs_nonneg (height l m (orient b (cos (y/sqrt m))))) (abs_nonneg (g (orient b (cos (y/sqrt m)))))) hi
      unfold bound K;apply (mul_le_mul_of_nonneg_right (h2.trans h1) (sq_nonneg y)).trans_eq;ring
    · rw [sectorProfile,Set.indicator_of_notMem h,norm_zero]
      exact mul_nonneg hK (mul_nonneg (sq_nonneg _) (exp_pos _).le)
  have hD:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) bound
    (Eventually.of_forall (fun m=>(raw_profile_cont hg l b m).aestronglyMeasurable.indicator measurableSet_Iic))
    ((eventually_ge_atTop (1:ℕ)).mono (fun m hm=> (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun y hy=>hB m hm y hy)))) hI
    (Eventually.of_forall (fun y=>sector_point ht b hg y))
  simpa [sectorProfile,l,radialMass,MeasureTheory.integral_const_mul] using hD
#print axioms sector_limit
end LQG.Continuum.Angular
