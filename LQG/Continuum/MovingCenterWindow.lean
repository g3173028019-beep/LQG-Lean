import LQG.Continuum.JointCenterLimit
/-! Shrinking angular window at variable four-volume, for the genuine
link-Haar lattice distribution. The threshold 1-c/V controls a
plaquette operator-norm distance of order 1/s² for side s. The sufficient
growth law V² log m=o(m) compensates area accumulation of holonomy errors. -/
noncomputable section
open Real Filter
open scoped Topology
namespace LQG.Continuum.Sheet.Twist
open LQG.Continuum.MatrixClass LQG.Continuum.Angular LQG.Continuum.CenterResidue
def movingCut (l:ℕ) (c:ℝ):ℝ:=1-c/(volumeSites l:ℝ)
theorem sites_ge_one (l:ℕ):(1:ℝ) ≤ volumeSites l:=by
  have hn:0 < volumeSites l:=by unfold volumeSites;positivity
  have hn':1 ≤ volumeSites l:=hn
  exact_mod_cast hn'
theorem cut_lt (l:ℕ) {c:ℝ} (hc:0<c):movingCut l c<1:=by
  have h:0 < (volumeSites l:ℝ):=zero_lt_one.trans_le (sites_ge_one l)
  unfold movingCut;linarith [div_pos hc h]
theorem cut_rate (l:ℕ) {c:ℝ} (hc:0<c) (hc':c≤1/51):decay (movingCut l c)=movingCut l c:=by
  unfold decay;apply max_eq_left
  have h:=div_le_self hc.le (sites_ge_one l)
  have hr:rate=50/51:=by norm_num [rate,tilt]
  unfold movingCut;rw [hr];linarith

private theorem exponent (L:ℕ→ℕ)
    (h:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)^2*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)^2*(log baseCost+13*log (m:ℝ))/(m:ℝ)) atTop (𝓝 0):=by
  have hl:Tendsto (fun m:ℕ=>log (m:ℝ)) atTop atTop:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq:Tendsto (fun m:ℕ=>(13:ℝ)+log baseCost/log (m:ℝ)) atTop (𝓝 13):=by
    simpa using (hl.const_div_atTop (log baseCost)).const_add 13
  have hh:=(hq.mul h)
  simp only [mul_zero] at hh
  apply hh.congr';filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
  have hz:(log (m:ℝ))≠0:=(log_pos (by exact_mod_cast (show (1:ℕ) < m by omega))).ne'
  field_simp [hz];ring

theorem moving_concentration {t c:ℝ} (ht:t∈band) (hc:0<c) (hc':c≤1/51) (L:ℕ→ℕ)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)^2*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>defectFraction (L m) (movingCut (L m) c) t m) atTop (𝓝 0):=by
  have high:∀ᶠ m:ℕ in atTop,(volumeSites (L m):ℝ)^2*(log baseCost+13*log (m:ℝ))/(m:ℝ)<c:=
    (exponent L hV).eventually_lt_const hc
  have vanish:Tendsto (fun m:ℕ=>momentBound*(m:ℝ)⁻¹) atTop (𝓝 0):=by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul momentBound
  apply squeeze_zero' ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>(normalized_defect_bound (cut_lt (L m) hc) ht _ hm).1) _ vanish
  filter_upwards [high,eventually_ge_atTop (2:ℕ)] with m h hm
  let v:ℝ:=volumeSites (L m)
  have hv:1 ≤ v:=sites_ge_one _
  have hp:0<v:=zero_lt_one.trans_le hv
  have hm0:0<(m:ℝ):=by exact_mod_cast (show 0 < m by omega)
  have hml:0 ≤ log (m:ℝ):=log_nonneg (by exact_mod_cast (show (1:ℕ) ≤ m by omega))
  have hH:v^2*(log baseCost+13*log (m:ℝ)) ≤ c*m:=((div_lt_iff₀ hm0).mp h).le
  have hcalc:v*(log baseCost+12*log (m:ℝ))+(m:ℝ)*(-c/v) ≤ -log (m:ℝ):=by
    have hvlog:v*log (m:ℝ) ≤ v^2*log (m:ℝ):=mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hv)]) hml
    apply (mul_le_mul_iff_of_pos_right hp).mp
    field_simp [hp.ne'];nlinarith only [hH,hvlog]
  apply (normalized_defect_bound (cut_lt (L m) hc) ht _ (by omega:1 ≤ m)).2.trans
  rw [rate_volume,cut_rate _ hc hc']
  apply mul_le_mul_of_nonneg_left _ momentBound_nonneg
  have hr:0 ≤ movingCut (L m) c:=by rw [←cut_rate _ hc hc'];exact (rate_guard (cut_lt _ hc)).1.le
  have hR:movingCut (L m) c ≤ exp (-c/v):=by
    change 1-c/v ≤ _;convert add_one_le_exp (-c/v) using 1 <;> ring
  have hPow:(baseCost*(m:ℝ)^12)^volumeSites (L m)=exp (v*(log baseCost+12*log (m:ℝ))):=by
    rw [show v=(volumeSites (L m):ℝ) from rfl,exp_natCast_mul,exp_add,exp_log cost_pos,
      show (12:ℝ)*log (m:ℝ)=(12:ℕ)*log (m:ℝ) by norm_num,exp_natCast_mul,exp_log hm0]
  calc _ ≤ (baseCost*(m:ℝ)^12)^volumeSites (L m)*(exp (-c/v))^m:=
             mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hR m) (by positivity [cost_pos])
       _=exp (v*(log baseCost+12*log (m:ℝ))+(m:ℝ)*(-c/v)):=by rw [hPow,←exp_natCast_mul,exp_add]
       _≤exp (-log (m:ℝ)):=exp_le_exp.mpr hcalc
       _=(m:ℝ)⁻¹:=by rw [exp_neg,exp_log hm0]
#print axioms moving_concentration
end LQG.Continuum.Sheet.Twist
