import LQG.Phenomenology.RotatingHorizonSharpArea
import LQG.Phenomenology.RotatingHorizonSubextensiveSlope

/-! # A positive all-colour entropy band at finite angular-to-area ratio
If c/A→v with 0<uv<1, the macroscopic label does not remove all stationary
entropy. One genuine return puncture explicitly realizes every stationary
microstate in the remaining area A−u√[c(c+2)]. The resulting lower slope
β₀(1−uv) and the strictly sub-stationary upper slope bracket the true count;
no equality, saddle solution, or fixed-width spectral window is postulated. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Filter
open scoped Topology
noncomputable section

theorem area_lower_color {u:ℝ}(hu:0<u)(c:ℕ):u*(c:ℝ)≤colorArea u c:=by
  unfold colorArea;apply mul_le_mul_of_nonneg_left _ hu.le;apply le_sqrt_of_sq_le;nlinarith only [Nat.cast_nonneg (α:=ℝ) c]

theorem marked_fraction {ι:Type*}{l:Filter ι}{A:ι→ℝ}{c:ι→ℕ}{v u:ℝ}(hu:0<u)
    (hA:Tendsto A l atTop)(hv:Tendsto (fun i=>(c i:ℝ)/A i) l (𝓝 v)):
    Tendsto (fun i=>colorArea u (c i)/A i) l (𝓝 (u*v)):=by
  have hl:=hv.const_mul u
  have h2:=hA.const_div_atTop 2;have hh:=(hv.add h2).const_mul u;rw [add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
  · filter_upwards [hA.eventually_gt_atTop 0] with i hi;rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (area_lower_color hu _) hi.le
  · filter_upwards [hA.eventually_gt_atTop 0] with i hi;rw [←add_div,←mul_div_assoc];exact div_le_div_of_nonneg_right (area_upper hu (le_refl (c i))) hi.le

theorem macroscopic_band {ι:Type*}{l:Filter ι}{A:ι→ℝ}{c k:ι→ℕ}{v u β:ℝ}(hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)
    (hA:Tendsto A l atTop)(hk:Tendsto k l atTop)(hc:∀ᶠ i in l,c i≤k i)
    (hv:Tendsto (fun i=>(c i:ℝ)/A i) l (𝓝 v))(hv0:0<v)(hv1:u*v<1):
    (∀ b<β*(1-u*v),∀ᶠ i in l,b<log (micro (k i) u hu (A i) (c i):ℝ)/A i) ∧
    (∃ ε:ℝ,0<ε ∧ ∀ᶠ i in l,log (micro (k i) u hu (A i) (c i):ℝ)/A i≤β-ε):=by
  let B(i:ι):ℝ:=A i-colorArea u (c i)
  have hw:=marked_fraction hu hA hv
  have hratio:Tendsto (fun i=>B i/A i) l (𝓝 (1-u*v)):=by
    apply ((tendsto_const_nhds (x:=(1:ℝ))).sub hw).congr';filter_upwards [hA.eventually_gt_atTop 0] with i hi;unfold B;rw [sub_div,div_self hi.ne']
  have hz:0<(1-u*v)/2:=by linarith
  have hB:Tendsto B l atTop:=by
    apply tendsto_atTop_mono' l _ ((tendsto_const_mul_atTop_of_pos hz).mpr hA)
    filter_upwards [hratio.eventually_const_lt (show (1-u*v)/2<1-u*v by linarith),hA.eventually_gt_atTop 0] with i h hp;exact ((lt_div_iff₀ hp).mp h).le
  have cmp:∀ᶠ i in l,0<(micro (k i) u hu (B i) 0:ℝ) ∧ (micro (k i) u hu (B i) 0:ℝ)≤(micro (k i) u hu (A i) (c i):ℝ):=by
    filter_upwards [hB.eventually_gt_atTop 0,hc] with i hi hci;exact ⟨lt_of_lt_of_le (by norm_num) (micro_vac_pos _ hu hi.le),insert_return hci hu (sub_nonneg.mp hi.le)⟩
  constructor
  · intro b h;have low:=((joint_entropy_rate hB hk hu hb hr).mul hratio).eventually_const_lt h
    filter_upwards [low,cmp,hB.eventually_gt_atTop 0,hA.eventually_gt_atTop 0] with i H hcmp hB' hp
    have eq:log (micro (k i) u hu (B i) 0:ℝ)/B i*(B i/A i)=log (micro (k i) u hu (B i) 0:ℝ)/A i:=by field_simp [hB'.ne']
    rw [eq] at H;exact H.trans_le (div_le_div_of_nonneg_right (log_le_log hcmp.1 hcmp.2) hp.le)
  · obtain ⟨ε,C,hε,hC,H⟩:=macroscopic_suppression hu hb hr (show 0<v/2 by positivity)
    refine ⟨ε/2,by positivity,?_⟩
    have er:=(hA.const_div_atTop (log C)).eventually_lt_const (show (0:ℝ)<ε/2 by positivity)
    filter_upwards [hv.eventually_const_lt (show v/2<v by linarith),er,cmp,hc,hA.eventually_gt_atTop 0] with i hi hci hcmp hki hp
    have hm: (micro (k i) u hu (A i) (c i):ℝ)≤macroCount (k i) u hu (v/2) (A i):=by exact_mod_cast individual_le_macro hu hki ((lt_div_iff₀ hp).mp hi).le
    have L:=log_le_log (hcmp.1.trans_le hcmp.2) (hm.trans (H _ _ hp.le));rw [log_mul hC.ne' (exp_pos _).ne',log_exp] at L
    rw [div_le_iff₀ hp];have er':= (div_lt_iff₀ hp).mp hci;linarith only [L,er']

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.macroscopic_band
