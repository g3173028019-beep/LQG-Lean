import LQG.SpinFoam.MelonResonantFace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! Explicit mod-4π admissible-spin condition for the doubly traversed
melon face, including the geometric spinor twist. An uncompensated boost
is not a discrete stationary label. Dropping that twist is allowed only
in the untwisted convention, not for arbitrary off-shell boundary frames. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section
def rate(x:Point)(e:Face):ℝ:=Real.log (sizeSq (transport (fixLast x.1 e.1.2) (chart (x.2 e)))/sizeSq (transport (fixLast x.1 e.1.1) (chart (x.2 e))))
def rot(D:Boundary)(u:Rays)(x:Point)(e:Face):ℂ:=angular (transport (fixLast x.1 e.1.1) (chart (x.2 e))) (transport (fixLast x.1 e.1.2) (chart (x.2 e))) (front u e) (back D u e)
def twist(A B:Boundary)(t:Sample)(e:Face):ℂ:=conj (rot A t.1 t.2.1 e)*rot B t.1 t.2.2 e
def boostDifference(t:Sample)(e:Face):ℝ:=rate t.2.2 e-rate t.2.1 e
lemma actual_split(γ:ℝ)(D:Boundary)(u:Rays)(x:Point)(e:Face):phase γ D u x e=exp (↑(γ*rate x e/2)*I)*rot D u x e:=by
  simp only [phase,eprlIntegrand,coherentKernel,pow_one,Nat.cast_one,rate,rot];congr 2;push_cast;ring
lemma closed_phase(γ:ℝ)(A B:Boundary)(t:Sample)(e:Face):
    cycle γ A B t e=exp (↑(γ*boostDifference t e/2)*I)*twist A B t e:=by
  rw [cycle,actual_split,actual_split,map_mul,←exp_conj];unfold twist boostDifference
  rw [show conj (↑(γ*rate t.2.1 e/2)*I)= -(↑(γ*rate t.2.1 e/2):ℂ)*I by rw [map_mul,conj_ofReal,conj_I];ring]
  rw [show (↑(γ*(rate t.2.2 e-rate t.2.1 e)/2):ℂ)*I= -(↑(γ*rate t.2.1 e/2):ℂ)*I+↑(γ*rate t.2.2 e/2)*I by push_cast;ring,exp_add];ring
lemma resonance_period(x:ℝ):exp (↑(x/2)*I)=1 ↔ ∃k:ℤ,x=4*Real.pi*k:=by
  rw [exp_eq_one_iff]
  constructor
  · rintro ⟨k,h⟩;refine ⟨k,?_⟩;have j:=congrArg Complex.im h;push_cast at j;simp [mul_im] at j;linarith
  · rintro ⟨k,rfl⟩;use k;push_cast;ring
lemma closed_angle(γ:ℝ)(A B:Boundary)(t:Sample)(e:Internal)(unit:‖twist A B t e‖=1):
    cycle γ A B t e=1 ↔ ∃k:ℤ,γ*boostDifference t e+2*arg (twist A B t e)=4*Real.pi*k:=by
  let d:=twist A B t e
  have ph:exp (↑(arg d)*I)=d:=by simpa only [unit,ofReal_one,one_mul,d] using norm_mul_exp_arg_mul_I (twist A B t e)
  have add:exp (↑(γ*boostDifference t e/2)*I)*d=exp (↑((γ*boostDifference t e+2*arg d)/2)*I):=by
    calc _=exp (↑(γ*boostDifference t e/2)*I)*exp (↑(arg d)*I):=congrArg _ ph.symm
         _=_:=by rw [←exp_add];congr 1;push_cast;ring
  rw [closed_phase];change exp (↑(γ*boostDifference t e/2)*I)*d=1 ↔ _
  rw [add,resonance_period]
#print axioms closed_angle
end
end LQG.SpinFoam.Melon
