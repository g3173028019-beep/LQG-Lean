import LQG.Phenomenology.SolvableClockPropagationFront

/-! # Uniform control of the moving front required for algebraic clock tails
Set v=−log(F_N(t)) with F_N(t)=tanh(t/2)^(2N). An exponential random
coordinate v has exactly the front's positive response distribution.
The inverse has explicit bounds uniform through its early tail, where
knowing a limiting Gumbel distribution alone does not control moments. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature Real Filter Set
open scoped Topology
noncomputable section

def count (n:ℕ):ℝ:=(n:ℝ)+1
def inlet (n:ℕ)(v:ℝ):ℝ:=v/(2*count n)
def timeQ (n:ℕ)(v:ℝ):ℝ:=log ((1+exp (-inlet n v))/(1-exp (-inlet n v)))

theorem count_pos (n:ℕ):0<count n:=by unfold count;positivity

theorem quantile_bounds (n:ℕ){v:ℝ}(hv:0<v):
    centerTime n-log (2*v)≤timeQ n v ∧ timeQ n v≤centerTime n+log (1+1/v):=by
  let x:=inlet n v;have hx:0<x:=div_pos hv (mul_pos (by norm_num) (count_pos n))
  let q:=exp (-x);have hq:0<q:=exp_pos _
  have hq1:q<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hd:0<1-q:=sub_pos.mpr hq1
  have hden:1-q≤x:=by linarith [add_one_le_exp (-x)]
  have hqe:q*(1+x)≤1:=by
    have :=mul_le_mul_of_nonneg_left (add_one_le_exp x) hq.le
    rw [show q*exp x=1 from (Real.exp_add (-x) x).symm.trans (by simp)] at this;linarith
  have hlo:1/x≤(1+q)/(1-q):=by apply (div_le_div_iff₀ hx hd).mpr;nlinarith [mul_pos hq hx]
  have hhi:(1+q)/(1-q)≤2*(1+x)/x:=by apply (div_le_div_iff₀ hd hx).mpr;nlinarith [mul_lt_mul_of_pos_right hq1 hx]
  have hn:=count_pos n
  have C:centerTime n=log (4*count n):=rfl
  change _≤log ((1+q)/(1-q)) ∧ log ((1+q)/(1-q))≤_
  constructor
  · rw [C,←log_div (by positivity) (by positivity)];apply (log_le_log (by positivity) _)
    convert hlo using 1;dsimp [x,inlet];field_simp [hv.ne',hn.ne'] <;> ring
  · rw [C,←log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity) (hhi.trans _)
    calc 2*(1+x)/x=2+4*count n/v:=by dsimp [x,inlet];field_simp [hn.ne',hv.ne'];ring
         _≤4*count n*(1+1/v):=by
           have hc:1≤count n:=by unfold count;linarith [Nat.cast_nonneg (α:=ℝ) n]
           rw [mul_add,mul_one,mul_one_div];linarith only [hc]

theorem center_infty:Tendsto centerTime atTop atTop:=
  Real.tendsto_log_atTop.comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<4)).2 (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

theorem quantile_infty {v:ℝ}(hv:0<v):Tendsto (fun n=>timeQ n v) atTop atTop:=
  tendsto_atTop_mono (fun n=>(quantile_bounds n hv).1) (by simpa only [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-log (2*v)) center_infty))

theorem relative_quantile {v:ℝ}(hv:0<v):Tendsto (fun n=>centerTime n/timeQ n v) atTop (𝓝 1):=by
  have h:=quantile_infty hv
  have hb:Tendsto (fun n=>1-log (1+1/v)/timeQ n v) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (h.const_div_atTop _)
  have ht:Tendsto (fun n=>1+log (2*v)/timeQ n v) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (h.const_div_atTop _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ht
  · filter_upwards [h.eventually_gt_atTop 0] with n hn;have hh:timeQ n v≤centerTime n+log (1+1/v):=(quantile_bounds n hv).2;generalize log (1+1/v)=a at *;field_simp [hn];linarith
  · filter_upwards [h.eventually_gt_atTop 0] with n hn;have hh:centerTime n-log (2*v)≤timeQ n v:=(quantile_bounds n hv).1;generalize log (2*v)=a at *;field_simp [hn];linarith

theorem early_weight_bound {v R:ℝ}(hv:0<v)(hR:0<R){n:ℕ}(ht:R≤timeQ n v):centerTime n/timeQ n v≤1+2*v/R:=by
  have h:= (quantile_bounds n hv).1;have hb:=log_le_sub_one_of_pos (show 0<2*v by positivity)
  have hpos:=hR.trans_le ht
  calc _≤1+2*v/timeQ n v:=by field_simp [hpos];linarith
       _≤_:=add_le_add_right (div_le_div_of_nonneg_left (by positivity) hR ht) _

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.relative_quantile
