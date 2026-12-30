import LQG.Kinematics.PolymerFixedGraphUV
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
/-! Actual real carrier for the angular Schwinger average. The massive
three-dimensional Fourier transform is deliberately *not* asserted here:
this file specializes only the stated massless heat expression. -/
noncomputable section
namespace LQG.Kinematics.Polymer.Spatial.Heat.RealCarrier
open MeasureTheory
def E (x:ℝ):ℝ:=Real.exp (-x)
theorem cont (f:Test ℝ):Continuous (fun u=>value E u f):=by
 induction f with
 | c=>exact continuous_const
 | u=>exact continuous_id
 | add _ _ h k=>exact h.add k
 | mul _ _ h k=>exact h.mul k
 | scale _ _ h=>exact continuous_const.mul h
 | negExp _ h=>exact Real.continuous_exp.comp h.neg
def integralA : Angular E where
 avg f:=∫u:ℝ in 0..1,value E u f
 const a:=by simp [value]
 add f g:=intervalIntegral.integral_add ((cont f).intervalIntegrable _ _) ((cont g).intervalIntegrable _ _)
 scal a f:=intervalIntegral.integral_const_mul a _
 order f g h:=intervalIntegral.integral_mono_on (by norm_num) ((cont f).intervalIntegrable _ _)
   ((cont g).intervalIntegrable _ _) (fun u hu=>h u hu.1 hu.2)
 quadratic:=by change 3*(∫u:ℝ in 0..1,u*u)=1;rw [show (fun u:ℝ=>u*u)=(fun u=>u^2) by funext x;ring];norm_num [intervalIntegral.integral_pow]
 quartic:=by change 5*(∫u:ℝ in 0..1,(u*u)*(u*u))=1;rw [show (fun u:ℝ=>(u*u)*(u*u))=(fun u=>u^4) by funext x;ring];norm_num [intervalIntegral.integral_pow]
theorem dE (x:ℝ):HasDerivAt E (-E x) x:=by
 convert! (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg using 1 <;> simp [E]
def expBounds:ExponentialBounds E where
 nonneg x h:=by unfold E;have :=Real.exp_le_one_iff.mpr (neg_nonpos.mpr h);linarith
 upper x _:=by unfold E;linarith [Real.add_one_le_exp (-x)]
 inverse x _:=by
   unfold E;have q:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
   rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at q;nlinarith
 taylor x h:=by
   let f:=fun y:ℝ=>1-y+y^2/2-E y
   have diff (a:ℝ):HasDerivAt f (-1+a+E a) a:=by
     convert! ((((hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a)).add ((hasDerivAt_pow 2 a).div_const 2)).sub (dE a)) using 1 <;> ring
   have inc:Monotone f:=monotone_of_hasDerivAt_nonneg diff (by intro a;unfold E;linarith [Real.add_one_le_exp (-a)])
   have q:=inc h;dsimp [f,E] at *;simp only [neg_zero,Real.exp_zero] at q;nlinarith
theorem direct (ρ:ℝ)(h:0≤ρ):let D:=∫u:ℝ in 0..1,1-Real.exp (-(ρ*(1-u*u)))
 0≤D ∧ 3*D≤2*ρ ∧ 10*ρ-4*ρ*ρ≤15*D ∧ 2*ρ≤3*(1+ρ)*D:=by
 simpa [integralA,E,loss,value,v,u2,sub_eq_add_neg] using covariance_bounds integralA expBounds ρ h
#print axioms direct
end LQG.Kinematics.Polymer.Spatial.Heat.RealCarrier
