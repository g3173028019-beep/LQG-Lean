import LQG.Phenomenology.HorizonAnyPhysicalWindow
import Mathlib.Order.Lattice.Nat

/-! # Exact closed-window measurement, both area endpoints retained
To count [A−ε,A+ε] we must subtract the number of states *strictly*
below the lower endpoint. Cumulative counts are integer-valued and
monotone, so that number is an actual attained count at a lower budget,
not a smooth-area or limiting-state approximation. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Set Real Filter
open scoped Topology
noncomputable section

private def lowerCounts(k:ℕ)(u:ℝ)(hu:0<u)(T:ℝ)(c:ℕ):Set ℕ:=(fun b=>micro k u hu b c) '' Iio T
def strictStates(k:ℕ)(u:ℝ)(hu:0<u)(T:ℝ)(c:ℕ):ℕ:=sSup (lowerCounts k u hu T c)

private theorem lower_nonempty (k:ℕ){u:ℝ}(hu:0<u)(T:ℝ)(c:ℕ):(lowerCounts k u hu T c).Nonempty:=
  (nonempty_Iio (a:=T)).image _

private theorem lower_upper (k:ℕ){u:ℝ}(hu:0<u)(T:ℝ)(c:ℕ):micro k u hu T c ∈ upperBounds (lowerCounts k u hu T c):=by
  rintro _ ⟨b,hb,rfl⟩;have H:=budget_mono k hu c (le_of_lt hb);unfold stateCount at H;exact_mod_cast H

theorem strict_attained (k:ℕ){u:ℝ}(hu:0<u)(T:ℝ)(c:ℕ):
    ∃b:ℝ,b<T ∧ micro k u hu b c=strictStates k u hu T c:=by
  exact Nat.sSup_mem (lower_nonempty k hu T c) ⟨_,lower_upper k hu T c⟩

theorem strict_le_same (k:ℕ){u:ℝ}(hu:0<u)(T:ℝ)(c:ℕ):strictStates k u hu T c≤micro k u hu T c:=
  csSup_le (lower_nonempty k hu T c) (lower_upper k hu T c)

theorem subcut_le_strict (k:ℕ){u b T:ℝ}(hu:0<u)(hb:b<T)(c:ℕ):micro k u hu b c≤strictStates k u hu T c:=
  le_csSup ⟨_,lower_upper k hu T c⟩ ⟨b,hb,rfl⟩

def closedShell (k:ℕ)(u:ℝ)(hu:0<u)(A ε:ℝ)(c:ℕ):ℝ:=stateCount k u hu (A+ε) c-strictStates k u hu (A-ε) c

theorem half_inside_closed(k:ℕ){u ε:ℝ}(hu:0<u)(he:0≤ε)(A:ℝ)(c:ℕ):
    shellCount k u hu A ε c≤closedShell k u hu A ε c:=by
  apply sub_le_sub (budget_mono k hu c (le_add_of_nonneg_right he))
  unfold stateCount;exact_mod_cast strict_le_same k hu (A-ε) c

theorem closed_inside_cumulative(k:ℕ){u:ℝ}(hu:0<u)(A ε:ℝ)(c:ℕ):
    closedShell k u hu A ε c≤stateCount k u hu (A+ε) c:=sub_le_self _ (Nat.cast_nonneg _)

theorem closed_stationary {ι:Type*}{l:Filter ι}{A:ι→ℝ}{k:ι→ℕ}
    (hA:Tendsto A l atTop)(hk:Tendsto k l atTop){u β ε:ℝ}(hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(he:0<ε):
    Tendsto (fun i=>log (closedShell (k i) u hu (A i) ε 0)/A i) l (𝓝 β):=by
  let B:=fun i=>A i+ε;have hB:Tendsto B l atTop:=tendsto_atTop_add_const_right l ε hA
  have rat:Tendsto (fun i=>B i/A i) l (𝓝 1):=by
    have H:=(hA.const_div_atTop ε).const_add 1;rw [add_zero] at H
    apply H.congr';filter_upwards [hA.eventually_gt_atTop 0] with i hi;unfold B;rw [add_div,div_self hi.ne']
  have upper:Tendsto (fun i=>log (stateCount (k i) u hu (B i) 0)/A i) l (𝓝 β):=by
    have H:=(joint_entropy_rate hB hk hu hb hr).mul rat;rw [mul_one] at H
    apply H.congr';filter_upwards [hB.eventually_gt_atTop 0] with i hi;unfold stateCount;field_simp [hi.ne']
  obtain ⟨D,pos⟩:=narrow_nonempty hu he
  have P:∀ᶠ i in l,0<shellCount (k i) u hu (A i) ε 0:=by
    filter_upwards [hA.eventually_ge_atTop D,hk.eventually_ge_atTop 2] with i hi K;exact pos _ K _ hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (physical_window_law hA hk hu hb hr he) upper
  · filter_upwards [P,hA.eventually_gt_atTop 0] with i p a
    exact div_le_div_of_nonneg_right (log_le_log p (half_inside_closed _ hu he.le _ 0)) a.le
  · filter_upwards [P,hA.eventually_gt_atTop 0] with i p a
    exact div_le_div_of_nonneg_right (log_le_log (p.trans_le (half_inside_closed _ hu he.le _ _)) (closed_inside_cumulative _ hu _ _ _)) a.le

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.closed_stationary
#print axioms LQG.Phenomenology.Horizon.AllSpin.strict_attained
