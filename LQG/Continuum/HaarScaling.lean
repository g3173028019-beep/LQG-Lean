import LQG.Continuum.HaarWindow
import Mathlib.MeasureTheory.Integral.Gamma
/-! Exact change of variables from the physical positive/negative SU(2)
hemispheres to their scaled profiles. The leading independent Haar
normalization is fixed, including its m^(−3/2) power. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped BigOperators Topology Interval
namespace LQG.Continuum.Angular
open HanFace CenterResidue

def scale (m:ℕ) := (sqrt (m:ℝ))^3
def density (l:ℝ) (b:Bool) (g:ℝ→ℝ) (m:ℕ) (u:ℝ) :=
  height l m (orient b (cos u))*g (orient b (cos u))*(sin u)^2
def hemi (l:ℝ) (b:Bool) (g:ℝ→ℝ) (m:ℕ) := ∫ u in (0:ℝ)..Real.pi/2,density l b g m u
def classMean (l:ℝ) (g:ℝ→ℝ) (m:ℕ) :=
  (2/Real.pi)*(∫ u in (0:ℝ)..Real.pi,density l false g m u)

theorem radialMass_eval : radialMass=sqrt (Real.pi/2) := by
  have h0 : radialMass=(1/2:ℝ)^(-(2+1)/2:ℝ)*(1/2)*Gamma ((2+1)/2) := by
    unfold radialMass
    calc _ = ∫ y in Ioi (0:ℝ), y^(2:ℝ)*exp (-(1/2:ℝ)*y^(2:ℝ)) := by
             apply setIntegral_congr_fun measurableSet_Ioi; intro y _
             change y^2*exp (-y^2/2)=y^(2:ℝ)*exp (-(1/2:ℝ)*y^(2:ℝ))
             rw [Real.rpow_two]; congr 2; ring
         _ = _ := integral_rpow_mul_exp_neg_mul_rpow (by norm_num:(0:ℝ)<2) (by norm_num:(-1:ℝ)<2) (by norm_num:(0:ℝ)<1/2)
  have h1 : (1/2:ℝ)^(-(2+1)/2:ℝ)=2*sqrt 2 := by
    rw [show (-(2+1)/2:ℝ)= -(1+1/2) by ring,rpow_neg (by norm_num : (0:ℝ)≤1/2),
      rpow_add (by norm_num:(0:ℝ)<1/2),rpow_one,←Real.sqrt_eq_rpow,Real.sqrt_div (by norm_num),Real.sqrt_one]
    field_simp [show sqrt 2≠0 by positivity]
  rw [h0,h1,show (2+1:ℝ)/2=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq,Real.sqrt_div Real.pi_nonneg]
  field_simp [show sqrt 2≠0 by positivity]
  ring_nf;rw [Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]

theorem gaussian_haar_constant : (2/Real.pi)*radialMass=sqrt (2/Real.pi) := by
  rw [radialMass_eval,sqrt_div Real.pi_nonneg,sqrt_div (by norm_num)]
  field_simp [Real.pi_ne_zero,show sqrt Real.pi≠0 by positivity,show sqrt 2≠0 by positivity]
  ring_nf
  rw [Real.sq_sqrt Real.pi_nonneg,Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]

private theorem jacobian {m:ℕ} (hm:1≤m) (y:ℝ) :
    y*sinc (y/sqrt m)=sqrt m*sin (y/sqrt m) := by
  by_cases hy:y=0
  · simp [hy]
  · have h0 : sqrt (m:ℝ)≠0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast (show 0<m by omega))
    rw [sinc_of_ne_zero (div_ne_zero hy h0)]
    field_simp

theorem scaling_identity {m:ℕ} (hm:1≤m) (l:ℝ) (b:Bool) (g:ℝ→ℝ) :
    (∫ y in Ioi (0:ℝ),sectorProfile l b g m y)=demodSign b m*scale m*hemi l b g m := by
  let s:=sqrt (m:ℝ)
  have hs : 0<s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<m by omega))
  have hb : 0≤edge m := by unfold edge;positivity
  rw [sectorProfile,MeasureTheory.setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,←intervalIntegral.integral_of_le hb]
  have h (y:ℝ) : rawProfile l b g m y=(demodSign b m*s^2)*density l b g m (y/s) := by
    have w:=congrArg (fun u:ℝ=>u^2) (jacobian hm y)
    change (y*sinc (y/sqrt m))^2=(sqrt m*sin (y/sqrt m))^2 at w
    dsimp only [rawProfile,density,s] at *
    linear_combination (demodSign b m*height l m (orient b (cos (y/sqrt m)))*g (orient b (cos (y/sqrt m))))*w
  have hEdge : edge m/s=Real.pi/2 := by change (s*(Real.pi/2))/s=Real.pi/2;field_simp
  rw [intervalIntegral.integral_congr (fun y _=>h y),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div _ hs.ne',zero_div,hEdge]
  simp only [smul_eq_mul,hemi,scale,s]
  ring

theorem hemi_tendsto {t:ℝ} (ht:t∈band) (b:Bool) {g:ℝ→ℝ} (hg:Continuous g) :
    Tendsto (fun m:ℕ=>demodSign b m*scale m*hemi (t^3/4) b g m) atTop
      (𝓝 ((centerLimit b t*g (orient b 1))*radialMass)) := by
  apply (sector_limit ht b hg).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  exact scaling_identity hm _ _ _

theorem circle_split (l:ℝ) {g:ℝ→ℝ} (hg:Continuous g) (m:ℕ) :
    classMean l g m=(2/Real.pi)*(hemi l false g m+hemi l true g m) := by
  have hc:Continuous (density l false g m) := by
    unfold density height orient;simp only [Bool.false_eq_true,ite_false];fun_prop
  have h : (∫u in Real.pi/2..Real.pi,density l false g m u)=hemi l true g m := by
    have hsub:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) (density l false g m) Real.pi
    rw [show Real.pi-Real.pi/2=Real.pi/2 by ring,sub_zero] at hsub
    rw [←hsub];unfold hemi
    apply intervalIntegral.integral_congr;intro u _
    simp [density,orient,Real.cos_pi_sub,Real.sin_pi_sub]
  unfold classMean
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (a:=0) (b:=Real.pi/2)) (hc.intervalIntegrable (a:=Real.pi/2) (b:=Real.pi)),h];rfl
#print axioms gaussian_haar_constant
#print axioms scaling_identity
#print axioms hemi_tendsto
#print axioms circle_split
end LQG.Continuum.Angular
