import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
namespace LQG.Canonical.AOS
noncomputable section
open Real
/-- Positive-mass angular sector, G=1. -/
def conn (d θ : ℝ) := θ/d
def triad (γ L m d θ : ℝ) := γ*L*m*d/sin θ
def regP (γ L m d θ : ℝ) :=
  triad γ L m d θ * (conn d θ - sin θ/d)/(2*γ*d)
def thetaForm (γ L m d θ dc dd : ℝ) :=
  triad γ L m d θ/(2*γ)*dc + regP γ L m d θ*dd
/-- The two coefficients of the induced potential in (m,θ). -/
def formM (k : ℝ → ℝ) (L m : ℝ) := -(L*m*deriv k m/(2*k m))
def formT (L m θ : ℝ) := L*m/(2*sin θ)
theorem potential_pullback {k M a : ℝ→ℝ} {γ L t v w kp : ℝ}
    (hm : HasDerivAt M v t) (ha : HasDerivAt a w t)
    (hk : HasDerivAt k kp (M t)) (hd : k (M t) ≠ 0) (hg : γ ≠ 0)
    (hs : sin (a t) ≠ 0) :
    thetaForm γ L (M t) (k (M t)) (a t)
      (deriv (fun s => conn (k (M s)) (a s)) t) (deriv (fun s => k (M s)) t) =
      formM k L (M t)*v + formT L (M t) (a t)*w := by
  have hδ : HasDerivAt (fun s => k (M s)) (kp*v) t := hk.comp t hm
  have hc : HasDerivAt (fun s => conn (k (M s)) (a s))
      ((w*k (M t)-a t*(kp*v))/(k (M t))^2) t := ha.div hδ hd
  rw [hc.deriv,hδ.deriv]; unfold thetaForm regP triad conn formM formT
  rw [hk.deriv]; field_simp [hd,hg,hs] <;> ring
/-- Coefficient of the actual reduced 2-form -dΘ on (∂m,∂θ). -/
def omega (k : ℝ→ℝ) (L m θ : ℝ) :=
  deriv (fun _ : ℝ => formM k L m) θ - deriv (fun x => formT L x θ) m
theorem omega_eval (k : ℝ→ℝ) (L m θ : ℝ) : omega k L m θ = -(L/(2*sin θ)) := by
  have h : HasDerivAt (fun x => formT L x θ) (L/(2*sin θ)) m := by
    simpa [formT] using (((hasDerivAt_id m).const_mul L).div_const (2*sin θ))
  simp [omega,h.deriv]
def bracket (k : ℝ→ℝ) (L : ℝ) (f g : ℝ→ℝ→ℝ) (m θ : ℝ) :=
  (deriv (fun x => f x θ) m * deriv (g m) θ -
   deriv (f m) θ * deriv (fun x => g x θ) m)/omega k L m θ
theorem angular_flow (k : ℝ→ℝ) {L : ℝ} (hL : L ≠ 0) (f : ℝ→ℝ→ℝ)
    (m θ : ℝ) (hs : sin θ ≠ 0) :
    bracket k L f (fun x _ => -L*x) m θ = -2*sin θ*deriv (f m) θ := by
  have h : HasDerivAt (fun x : ℝ => -L*x) (-L) m := by
    simpa using (hasDerivAt_id m).const_mul (-L)
  simp only [bracket,omega_eval,deriv_const,h.deriv,mul_zero,zero_sub]
  field_simp [hL,hs] <;> ring
#print axioms potential_pullback
#print axioms angular_flow
end
end LQG.Canonical.AOS
