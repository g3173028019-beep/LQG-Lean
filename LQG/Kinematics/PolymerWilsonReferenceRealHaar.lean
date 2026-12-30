import LQG.Kinematics.PolymerWilsonAllSpinCost
import LQG.Kinematics.TrefoilConditionalALFiber
import LQG.Kinematics.PunctureHaarMean
import LQG.Kinematics.TransverseArea
/-! Concrete ℝ/ℂ bridge to ordinary normalized matrix-SU(2) Haar and
all magnetic matrix entries. This adapter needs the pinned Mathlib
environment; it is recorded separately from the stock-core receipts. -/
noncomputable section
namespace LQG.Kinematics.Graph.MaterialWilson
open MeasureTheory Spin Spin.PW
open scoped ComplexConjugate
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.PetalOrientation.WilsonReference
open LQG.Kinematics.PetalOrientation.WilsonReference.Copy.AllSpin
open WilsonMatrix WilsonMatrix.HiddenLink
theorem continuous_tests {f:PetalOrientation.Spin ℝ→ℝ}(h:Fund.Test f):
 Continuous (fun g:SU2=>f (quaternion g)):=by
 induction h with
 | base p=>exact poly_cont p
 | fundamental=>dsimp [Fund.tr,quaternion,code,codeM,Q.tr];fun_prop
 | sum a b x y=>exact x.add y
 | scalar a p x=>exact continuous_const.mul x
 | @translated k f p x=>
   simpa only [Function.comp_apply,lift_mul] using x.comp (continuous_const.mul continuous_id:
     Continuous (fun g:SU2=>fromUnit k.val k.property*g))
def realReference:Fund.Haar ℝ:={KnotFiber.realMean with
 addTest:=by intro f k p q;exact integral_add
   ((continuous_tests p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
   ((continuous_tests q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
 scaleTest:=by intro a f _;exact integral_const_mul _ _
 moveTest:=by intro u f _;simpa only [lift_mul] using integral_mul_left_eq_self
   (μ:=H) (fun g:SU2=>f (quaternion g)) (fromUnit u.val u.property)}
theorem real_num (n:ℕ):num ℝ n=(n:ℝ):=by induction n with | zero=>rfl | succ n ih=>simp [num,ih]
def realSpectrum:PositiveSpectrum ℝ where
 a n:=Real.sqrt (Area.rad n)
 nn _:=Real.sqrt_nonneg _
 eigen n:=by
   rw [real_num]
   have p:0≤Area.rad n:=by unfold Area.rad;positivity
   nlinarith [Real.sq_sqrt p,show Area.rad n=(n:ℝ)/2*((n:ℝ)/2+1) from rfl]
/-- Character degree is irrelevant here: the two-copy replaced-edge
pair is just its two vacuum coefficients, including when the other
magnetic information/complex boundary state is entangled. -/
theorem one_integral (s:Label): (∫g,coefficient s g ∂H)=if s.twiceJ=0 then 1 else 0:=by
 by_cases h:s.twiceJ=0
 · simp [h,PL.Surface.scalar_spin_zero s h]
 · rw [if_neg h];exact PL.Surface.nontrivial_mean _ h
theorem magnetic_copy (s t:Label):
 (∫g,∫g',coefficient s g*star (coefficient t g') ∂H ∂H)=
 (if s.twiceJ=0 then 1 else 0)*(if t.twiceJ=0 then 1 else 0):=by
 have hconj:(∫g,star (coefficient t g) ∂H)=star (∫g,coefficient t g ∂H):=by
   change (∫g,conj (coefficient t g) ∂H)=conj (∫g,coefficient t g ∂H)
   exact integral_conj
 simp_rw [integral_const_mul,hconj,one_integral]
 rw [integral_mul_const,one_integral]
 split_ifs <;> simp_all
theorem magnetic_same (s t:Label):
 (∫g,coefficient s g*star (coefficient t g) ∂H)=
 if s=t then (s.twiceJ+1:ℂ)⁻¹ else 0:=schur_label s t
#print axioms magnetic_copy
#print axioms magnetic_same
#print axioms realReference
end LQG.Kinematics.Graph.MaterialWilson
