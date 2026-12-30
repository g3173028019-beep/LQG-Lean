import LQG.Kinematics.PolymerAffinePhaseSpaceAvg
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
/-! Specialized Lebesgue/complex single-mode carrier. Compactly supported
continuous wavefunctions suffice for density. This adapter requires
Mathlib receipts and is kept separate from the stock-core Weyl proof. -/
noncomputable section
namespace LQG.Kinematics.Polymer.Window.Weyl.Lebesgue
open MeasureTheory
def ordinary : TranslationIntegral ℝ ℂ where
 good f:=Integrable f
 eval f:=∫y:ℝ,f y
 zero:=integrable_zero _ _ _
 izero:=by simp
 add:=fun h k=>h.add k
 iadd:=fun h k=>integral_add h k
 translate:=fun h a=>h.comp_add_right a
 itranslate:=fun {_} _ a=>integral_add_right_eq_self _ a
def momentum (t y:ℝ):ℂ:=Complex.exp (Complex.I*(t*y:ℝ))
theorem corr_L1 (s:Matter.Scalars ℂ) (cb:Continuous s.bar) (ψ:ℝ→ℂ)
 (cψ:Continuous ψ) (kψ:HasCompactSupport ψ) (a t:ℝ):
 Integrable (regular s ψ (momentum t) a):=by
 have u:Continuous fun x:ℝ=>s.bar (ψ (x+a)):=cb.comp (cψ.comp (continuous_id.add continuous_const))
 have v:Continuous (momentum t):=by unfold momentum;fun_prop
 exact ((u.mul v).mul cψ).integrable_of_hasCompactSupport kψ.mul_left
theorem concrete_average {d:Nat} (g:Lattice d ℝ) (s:Matter.Scalars ℂ) (cb:Continuous s.bar)
 (ψ:ℝ→ℂ) (cψ:Continuous ψ) (kψ:HasCompactSupport ψ) (w:Nat) (h:List Int)
 (hd:h.length=d) (t:ℝ):
 (∫y:ℝ,sample s g ψ (momentum t) w h y)=
 val (choices w h)*(∫y:ℝ,s.bar (ψ (y+g.value h))*momentum t y*ψ y):=
 (average ordinary s g ψ (momentum t) w h hd (corr_L1 s cb ψ cψ kψ _ _)).2
#print axioms concrete_average
end LQG.Kinematics.Polymer.Window.Weyl.Lebesgue
