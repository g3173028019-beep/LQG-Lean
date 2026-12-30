import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic
/-! Multiplicity of a magnetic weight at fixed distance k from a growing
extremal weight. Falling factorials retain the exact finite-spin shift. -/
namespace LQG.SpinFoam.Magnetic
open Finset Filter
open scoped Topology
noncomputable section

theorem normalized_binomial (k:ℕ):Tendsto (fun n:ℕ=>(n.choose k:ℝ)/(n:ℝ)^k) atTop (𝓝 (1/(k.factorial:ℝ))):=by
  let z(i n:ℕ):ℝ:=1-(i:ℝ)/(n:ℝ)
  have Z(i:ℕ):Tendsto (z i) atTop (𝓝 1):=by
    have e:=tendsto_const_nhds (x:=(1:ℝ)) |>.sub (tendsto_const_nhds (x:=(i:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
    simpa [z] using e
  have T:=((tendsto_finsetProd (range k) (fun i _=>Z i)).div_const (k.factorial:ℝ))
  simp only [prod_const_one] at T
  apply T.congr'
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have H:=congrArg (fun a:ℕ=>(a:ℝ)) ((Nat.descFactorial_eq_prod_range n k).symm.trans (Nat.descFactorial_eq_factorial_mul_choose n k))
  push_cast at H
  have nz:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr hn0.ne'
  have e(i:ℕ)(hi:i∈range k):z i n=((n-i:ℕ):ℝ)/n:=by
    rw [Nat.cast_sub (le_trans (Nat.le_of_lt (mem_range.mp hi)) hn)];dsimp [z];field_simp
  change (∏i∈range k,z i n)/(k.factorial:ℝ)=_
  rw [prod_congr rfl e,prod_div_distrib,prod_const,card_range,H]
  field_simp

#print axioms normalized_binomial
end
end LQG.SpinFoam.Magnetic
