import LQG.Canonical.HolstTemporalJet
import LQG.Canonical.Integrated

/-! The time components of the *Lorentz* connection have six possible
variations. Integration by parts separates them into the compatible-spin
Gauss multiplier and the antisymmetric extrinsic-curvature multiplier.
There is a genuine spatial boundary current, not an automatic zero. -/
namespace LQG.Canonical.Cartan4
open Matrix MeasureTheory
noncomputable section

theorem gauge_parts (Γ E : Form1) (ξ : Field) (x : V3)
    (hξ : ∀ a,RegularIn ξ x a) (hE : ChartRegular E x) :
    ∑ a,E a x ⬝ᵥ covDerivative Γ ξ x a = divCurrent (gaugeBC ξ E) x - ξ x ⬝ᵥ gauss Γ E x := by
  have d (a : Coord) : scalarD (gaugeBC ξ E a) x a =
      E a x ⬝ᵥ covDerivative Γ ξ x a+ξ x ⬝ᵥ covDerivative Γ (E a) x a := by
    rw [dotProduct_comm (E a x)]; exact (hasDerivAlong_dot Γ ξ (E a) x a (hξ a) (hE a a)).deriv
  rw [divCurrent,gauss,dotProduct_sum]; simp_rw [d,Finset.sum_add_distrib]; ring

theorem cross_parts (E K : FiberForm) (θ : V3) :
    (∑ a,E a ⬝ᵥ (K a ⨯₃ θ))= - θ ⬝ᵥ extrinsicGauss K E := by
  simp only [extrinsicGauss,dotProduct_sum,neg_dotProduct,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have h:=dot_invariant (K a) (E a) θ
  rw [dotProduct_comm (K a ⨯₃ E a) θ] at h; linarith

def eulerTime (Γ K E : Form1) (ξ θ : Field) (α : ℝ) (x : V3) :=
  (ξ x+α • θ x) ⬝ᵥ gauss Γ E x+
   (θ x-α • ξ x) ⬝ᵥ extrinsicGauss (fun a=>K a x) (fun a=>E a x)

theorem temporal_parts (Γ K E : Form1) (ξ θ : Field) (α : ℝ) (x : V3)
    (hξ : ∀ a,RegularIn ξ x a) (hθ : ∀ a,RegularIn θ x a) (hE : ChartRegular E x) :
    fiberPair (fun a=>E a x) (multiplierForm Γ K ξ θ α x) =
    eulerTime Γ K E ξ θ α x-divCurrent (gaugeBC ξ E) x-α*divCurrent (gaugeBC θ E) x := by
  simp only [fiberPair,multiplierForm,dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_neg,smul_eq_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum]
  rw [gauge_parts Γ E ξ x hξ hE,gauge_parts Γ E θ x hθ hE,
    cross_parts (fun a=>E a x) (fun a=>K a x) (ξ x),cross_parts (fun a=>E a x) (fun a=>K a x) (θ x)]
  simp only [eulerTime,add_dotProduct,sub_dotProduct,smul_dotProduct,neg_dotProduct,smul_eq_mul]; ring

/-- Pointwise Euler equations after removing the displayed boundary divergence.
The rotation of boost/rotation test parameters is invertible for all real α,
including α=0. -/
theorem six_multiplier_equations (T G : V3) (α : ℝ) :
    (∀ v w : V3,(v+α • w) ⬝ᵥ T+(w-α • v) ⬝ᵥ G=0) ↔ T=0 ∧ G=0 := by
  constructor
  · intro h
    have hv (v : V3):=h v (α • v)
    have hw (v : V3):=h (-(α • v)) v
    have ht (v : V3) := hv v
    have hG (v : V3) := hw v
    simp only [sub_self,zero_dotProduct,add_zero,add_dotProduct,smul_dotProduct,smul_eq_mul] at ht
    simp only [neg_add_cancel,zero_dotProduct,zero_add,sub_dotProduct,smul_dotProduct,neg_dotProduct,smul_eq_mul] at hG
    have factor : 0<1+α^2:=by positivity
    constructor
    · funext i; have e:=ht (Pi.single i 1)
      simp only [single_dotProduct,one_mul] at e
      have eq : (1+α^2)*T i=0 := by linarith only [e]
      exact (mul_eq_zero.1 eq).resolve_left factor.ne'
    · funext i; have e:=hG (Pi.single i 1)
      simp only [single_dotProduct,one_mul] at e
      have eq : (1+α^2)*G i=0 := by linarith only [e]
      exact (mul_eq_zero.1 eq).resolve_left factor.ne'
  · rintro ⟨rfl,rfl⟩ _ _; simp

#print axioms temporal_parts
#print axioms six_multiplier_equations
end
end LQG.Canonical.Cartan4
