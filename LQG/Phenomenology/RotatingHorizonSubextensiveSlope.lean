import LQG.Phenomenology.RotatingHorizonSingleReturn
import LQG.Phenomenology.RotatingHorizonRelativeWeight

/-! # Sharp distinction between zero and positive asymptotic angular fractions
For all assignments of area and integer level independently tending to infinity,
with admissible external angular momentum c=o(A), the same stationary leading
area slope β₀ is attained by the true all-colour counts. This includes c→∞
(e.g. √A) and does not fix a universal logarithmic correction. For c≥vA with
v>0 the separate strict suppression theorem applies instead. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Filter
open scoped Topology
noncomputable section

theorem subextensive_entropy_rate {ι:Type*}{l:Filter ι}{A:ι→ℝ}{k c:ι→ℕ}
    (hA:Tendsto A l atTop)(hk:Tendsto k l atTop)(hc:∀ᶠ i in l,c i≤k i)
    (hJ:Tendsto (fun i=>(c i:ℝ)/A i) l (𝓝 0))
    {u β:ℝ}(hu:0<u)(hb:0<β)(hr:classicalPressure u β=1):
    Tendsto (fun i=>log (micro (k i) u hu (A i) (c i):ℝ)/A i) l (𝓝 β):=by
  let B(i:ι):ℝ:=A i-colorArea u (c i)
  have cost:=small_charge_cost hA hJ hu
  have hratio:Tendsto (fun i=>B i/A i) l (𝓝 1):=by
    have H:=(tendsto_const_nhds (x:=(1:ℝ))).sub cost;rw [sub_zero] at H
    apply H.congr';filter_upwards [hA.eventually_gt_atTop 0] with i hi;unfold B;rw [sub_div,div_self hi.ne']
  have hB:Tendsto B l atTop:=by
    apply tendsto_atTop_mono' l _ ((tendsto_const_mul_atTop_of_pos (by norm_num :(0:ℝ)<1/2)).mpr hA)
    filter_upwards [hratio.eventually_const_lt (by norm_num : (1/2:ℝ)<1),hA.eventually_gt_atTop 0] with i hi hpos
    exact ((lt_div_iff₀ hpos).mp hi).le
  have lower:Tendsto (fun i=>log (micro (k i) u hu (B i) 0:ℝ)/A i) l (𝓝 β):=by
    have H:=(joint_entropy_rate hB hk hu hb hr).mul hratio;rw [mul_one] at H
    apply H.congr';filter_upwards [hB.eventually_gt_atTop 0] with i hi;field_simp [hi.ne']
  have cmp:∀ᶠ i in l,0<(micro (k i) u hu (B i) 0:ℝ) ∧ (micro (k i) u hu (B i) 0:ℝ)≤(micro (k i) u hu (A i) (c i):ℝ):=by
    filter_upwards [hB.eventually_gt_atTop 0,hc] with i hi hc'
    exact ⟨lt_of_lt_of_le (by norm_num) (micro_vac_pos _ hu hi.le),insert_return hc' hu (sub_nonneg.mp hi.le)⟩
  apply tendsto_order.mpr;constructor
  · intro b h;filter_upwards [lower.eventually_const_lt h,cmp,hA.eventually_gt_atTop 0] with i hi cmp hpos
    exact hi.trans_le (div_le_div_of_nonneg_right (log_le_log cmp.1 cmp.2) hpos.le)
  · intro b h
    let t:=(β+b)/2;have ht:β<t:=by unfold t;linarith
    have htb:t<b:=by unfold t;linarith
    obtain ⟨C,hC,bound⟩:=uniform_spin_upper hu hb hr ht
    have er:=((hA.const_div_atTop (log C)).const_add t);rw [add_zero] at er
    filter_upwards [er.eventually_lt_const htb,hc,hA.eventually_gt_atTop 0,cmp] with i hi hc' hp cmp
    have pos:=cmp.1.trans_le cmp.2
    have H:=log_le_log pos (bound (k i) (A i) (c i) hp.le hc');rw [log_mul hC.ne' (exp_pos _).ne',log_exp] at H
    apply lt_of_le_of_lt _ hi
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne'];linarith only [H]

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.subextensive_entropy_rate
