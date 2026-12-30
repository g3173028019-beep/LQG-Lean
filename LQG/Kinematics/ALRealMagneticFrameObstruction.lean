import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! Ordinary-real endpoints of the spin lifting argument and the
exact angular integral. The covering-space lifting theorem itself
is a literature input, not an axiom added by this file. Checked with the pinned
Mathlib toolchain. -/
noncomputable section
open Set MeasureTheory
namespace LQG.Kinematics.RealMagneticFrame
theorem no_continuous_sign_cost {d:ℝ→ℝ}
 (cont:ContinuousOn d (Icc 0 1))(start:d 0=0)(finish:d 1=4)
 (binary:∀t∈Icc (0:ℝ) 1,d t=0 ∨ d t=4):False:=by
 have mid:(2:ℝ)∈Icc (d 0) (d 1):=by rw [start,finish];norm_num
 obtain ⟨t,ht,h⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) cont mid
 rcases binary t ht with e|e <;> linarith
def antider (x:ℝ):ℝ:=(Real.log (1+x)-Real.log (1-x))/2
theorem anti_derivative {x:ℝ}(h:x∈Ioo (-1:ℝ) 1):
 HasDerivAt antider (1-x^2)⁻¹ x:=by
 have a:(1+x)≠0:=by linarith [h.1]
 have b:(1-x)≠0:=by linarith [h.2]
 have c : (1-x^2) ≠ 0 := by
   have t : 0 < (1-x)*(1+x) := mul_pos (by linarith [h.2]) (by linarith [h.1])
   nlinarith
 have hp:=((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).log a
 have hm:=((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log b
 unfold antider
 convert (hp.sub hm).div_const (2:ℝ) using 1 <;> first | rfl | (simp [Pi.sub_apply,Pi.add_apply]; field_simp; ring)
theorem cutoff_integral {c:ℝ}(hc:0≤c)(h:c<1):
 (∫ y in -c..c, (1-y^2)⁻¹)=Real.log (1+c)-Real.log (1-c):=by
 have hc':-c≤c:=by linarith
 have inside:∀x∈uIcc (-c) c,x∈Ioo (-1:ℝ) 1:=by
   rw [uIcc_of_le hc'];intro x hx;constructor <;> linarith [hx.1,hx.2]
 have regular:ContinuousOn (fun y:ℝ=>(1-y^2)⁻¹) (uIcc (-c) c):=by
   have base : ContinuousOn (fun y : ℝ => 1-y^2) (uIcc (-c) c) := by fun_prop
   apply base.inv₀
   intro x hx;have t:=inside x hx
   have pos:0<(1-x)*(1+x):=by exact mul_pos (by linarith [t.2]) (by linarith [t.1])
   change 1-x^2 ≠ 0
   nlinarith
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
     (fun x hx=>anti_derivative (inside x hx)) regular.intervalIntegrable]
 simp [antider,sub_neg_eq_add];ring
end LQG.Kinematics.RealMagneticFrame
