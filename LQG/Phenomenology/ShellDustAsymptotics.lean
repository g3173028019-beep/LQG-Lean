import LQG.Phenomenology.ShellJunction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Late-time effective dust-source equation of state
For the dust shell, the source in (31)–(32) has explicit physical
pressure P=2πσ² and energy density ρ=6πσ²+3σ/x. In either the printed
(37) or the corrected log solution the dimensionless z=4π xσ vanishes.
The claimed quadratic dominance, and hence the radiation-like limit
(38), is incompatible with either profile at late radius. -/
namespace LQG.Phenomenology.ShellJunction
open Real Filter Set
open scoped Topology
noncomputable section

/-- Dimensionless radius r=x/x₀. false is the conserved log, true is the printed log. -/
def logArg (printed:Bool) (r:ℝ):ℝ:=sqrt (r-1)+(if printed then r else sqrt r)
def scaledDust (printed:Bool) (C r:ℝ):ℝ:=(-1+sqrt (1-1/r)*(C+log (logArg printed r)))/r

theorem arg_sandwich (b:Bool) {r:ℝ} (hr:2≤r):
    sqrt r≤logArg b r ∧ logArg b r≤2*r:=by
  have hsub:sqrt (r-1)≤r:=by
    have h:=Real.sqrt_le_self_iff.mpr (Or.inr (show 1≤r-1 by linarith));linarith
  have hs:sqrt r≤r:=Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  cases b
  · change sqrt r≤sqrt (r-1)+sqrt r ∧ sqrt (r-1)+sqrt r≤2*r
    constructor <;> linarith [sqrt_nonneg (r-1)]
  · change sqrt r≤sqrt (r-1)+r ∧ sqrt (r-1)+r≤2*r
    constructor <;> linarith [sqrt_nonneg (r-1)]

theorem dust_decay (b:Bool) (C:ℝ):Tendsto (scaledDust b C) atTop (𝓝 0):=by
  have hlog:Tendsto (fun r:ℝ=>log r/r) atTop (𝓝 0):=by
    simpa using (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).tendsto_div_nhds_zero
  have hc: Tendsto (fun r:ℝ=>(1+|C|+log 2)/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have ht:=hc.add hlog;rw [zero_add] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
  have hr0:0<r:=by linarith
  obtain ⟨ha,hb⟩:=arg_sandwich b hr
  have hs:1≤sqrt r:=by rw [Real.le_sqrt (by norm_num) hr0.le];linarith
  have hL:0≤log (logArg b r):=log_nonneg (hs.trans ha)
  have hL':log (logArg b r)≤log 2+log r:=by
    rw [←Real.log_mul (by norm_num) hr0.ne'];exact Real.log_le_log (by linarith) hb
  have hy:sqrt (1-1/r)≤1:=by rw [Real.sqrt_le_iff];constructor <;> nlinarith [one_div_pos.mpr hr0]
  rw [Real.norm_eq_abs,scaledDust,abs_div,abs_of_pos hr0]
  have he:|-1+sqrt (1-1/r)*(C+log (logArg b r))|≤1+|C|+log 2+log r:=calc
    _≤|(-1:ℝ)|+|sqrt (1-1/r)*(C+log (logArg b r))|:=abs_add_le .. 
    _≤1+(|C|+log (logArg b r)):=by
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_neg,abs_one]
      apply add_le_add_right;exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans ((abs_add_le C _).trans (by rw [abs_of_nonneg hL]))
    _≤_:=by linarith
  change _≤(1+|C|+log 2)/r+log r/r;rw [←add_div];exact div_le_div_of_nonneg_right he hr0.le

theorem dust_positive_eventually (b:Bool) (C:ℝ): ∀ᶠ r:ℝ in atTop,0 < scaledDust b C r:=by
  have hA:Tendsto (logArg b) atTop atTop:=tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop (2:ℝ)] with r h;exact (arg_sandwich b h).1) Real.tendsto_sqrt_atTop
  have hl:=Real.tendsto_log_atTop.comp hA
  filter_upwards [eventually_ge_atTop (2:ℝ),hl.eventually_gt_atTop (2-C)] with r hr hlog
  change 2-C<log (logArg b r) at hlog
  have hr0:0<r:=by linarith
  have hs:1/2≤sqrt (1-1/r):=by
    apply (Real.le_sqrt (by norm_num) (by have:= (div_le_one hr0).mpr (show 1≤r by linarith);linarith)).mpr
    have hh:(1:ℝ)/r≤1/2:=(div_le_div_iff₀ hr0 (by norm_num)).mpr (by linarith)
    linarith
  apply div_pos _ hr0;nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0≤C+log (logArg b r) by linarith)]

def effectiveEOS (z:ℝ):ℝ:=z/(3*z+6)

theorem stress_ratio (x σ:ℝ) (hx:0<x) (hσ:0<σ):
    (2*π*σ^2)/(6*π*σ^2+3*σ/x)=effectiveEOS (4*π*x*σ):=by
  unfold effectiveEOS;field_simp;ring

theorem not_radiation (b:Bool) (C:ℝ):
    Tendsto (fun r=>effectiveEOS (scaledDust b C r)) atTop (𝓝 0) ∧
    ¬Tendsto (fun r=>effectiveEOS (scaledDust b C r)) atTop (𝓝 (1/3)):=
  have hd:=dust_decay b C
  have hh:Tendsto (fun r=>effectiveEOS (scaledDust b C r)) atTop (𝓝 0):=by
    simpa only [effectiveEOS,Pi.div_def,mul_zero,zero_add,zero_div] using hd.div ((hd.const_mul 3).add_const 6) (by norm_num)
  ⟨hh,fun h=> (by norm_num : (0:ℝ)≠1/3) (tendsto_nhds_unique hh h)⟩

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.not_radiation
