import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Effective improved-dynamics LQC: flat FLRW with a massless scalar

Proper-time lapse one and positive-oriented volume. The input is the reduced
effective Hamiltonian and the bracket {b,V}=4πGγ, not a full-LQG assertion.
We differentiate the Hamiltonian, impose its constraint, and derive both
the Hubble and Raychaudhuri equations, including at the turning point.
-/

namespace LQG.Phenomenology.FlatFLRW

noncomputable section

structure Model where
  G : ℝ
  γ : ℝ
  lam : ℝ
  G_pos : 0 < G
  γ_pos : 0 < γ
  lam_pos : 0 < lam

/-- λ is the positive *length* corresponding to the area gap Δ=λ². -/
def rhoC (M : Model) : ℝ := 3 / (8 * Real.pi * M.G * M.γ ^ 2 * M.lam ^ 2)

def rho (V p : ℝ) : ℝ := p ^ 2 / (2 * V ^ 2)

def constraint (M : Model) (b V p : ℝ) : ℝ :=
  -(rhoC M * V) * Real.sin (M.lam * b) ^ 2 + p ^ 2 / (2 * V)

def bracket (M : Model) : ℝ := 4 * Real.pi * M.G * M.γ

def Hubble (M : Model) (b : ℝ) : ℝ :=
  Real.sin (M.lam * b) * Real.cos (M.lam * b) / (M.γ * M.lam)

theorem rhoC_pos (M : Model) : 0 < rhoC M := by
  have := M.G_pos; have := M.γ_pos; have := M.lam_pos
  unfold rhoC
  positivity

theorem shell_density (M : Model) {b V p : ℝ} (hV : 0 < V)
    (h : constraint M b V p = 0) :
    rho V p = rhoC M * Real.sin (M.lam * b) ^ 2 := by
  unfold constraint at h
  unfold rho
  field_simp [ne_of_gt hV] at h ⊢
  nlinarith

theorem shell_density_bounds (M : Model) {b V p : ℝ} (hV : 0 < V)
    (h : constraint M b V p = 0) : 0 ≤ rho V p ∧ rho V p ≤ rhoC M := by
  rw [shell_density M hV h]
  have hr := rhoC_pos M
  constructor
  · positivity
  · calc
      rhoC M * Real.sin (M.lam * b) ^ 2 ≤ rhoC M * 1 :=
        mul_le_mul_of_nonneg_left (by nlinarith [Real.sin_sq_add_cos_sq (M.lam*b), sq_nonneg (Real.cos (M.lam*b))]) hr.le
      _ = _ := by ring

/-- A rescaling of the fiducial comoving cell rescales both extensive inputs. -/
theorem cell_rescaling (M : Model) {s V : ℝ} (hs : 0 < s) (hV : 0 < V) (b p : ℝ) :
    constraint M b (s * V) (s * p) = s * constraint M b V p ∧
    rho (s * V) (s * p) = rho V p := by
  unfold constraint rho
  constructor <;> field_simp [ne_of_gt hs, ne_of_gt hV] <;> ring

theorem friedmann (M : Model) {b V p : ℝ} (hV : 0 < V)
    (h : constraint M b V p = 0) :
    Hubble M b ^ 2 =
      (8 * Real.pi * M.G / 3) * rho V p * (1 - rho V p / rhoC M) := by
  have hρ := (rhoC_pos M).ne'
  rw [shell_density M hV h]
  have hc : Real.cos (M.lam*b)^2 = 1 - Real.sin (M.lam*b)^2 := by
    linarith [Real.sin_sq_add_cos_sq (M.lam*b)]
  rw [mul_div_cancel_left₀ _ hρ]
  unfold Hubble rhoC
  rw [div_pow, mul_pow, hc]
  field_simp [M.G_pos.ne', M.γ_pos.ne', M.lam_pos.ne', Real.pi_ne_zero]
  <;> ring

theorem constraint_deriv_b (M : Model) (b V p : ℝ) :
    HasDerivAt (fun x => constraint M x V p)
      (-(rhoC M * V) * (2 * Real.sin (M.lam*b) * Real.cos (M.lam*b) * M.lam)) b := by
  have hs := (Real.hasDerivAt_sin (M.lam * b)).comp b
    ((hasDerivAt_id b).const_mul M.lam)
  apply (((hs.pow 2).const_mul (-(rhoC M * V))).add_const (p^2/(2*V))).congr_deriv
  simp only [Function.comp_apply, id_eq, mul_one, Nat.cast_ofNat, pow_one]
  ring

/-- Volume equation V̇ = -{b,V} ∂_b C = 3 V H. -/
theorem volume_hamilton_equation (M : Model) (b V p : ℝ) :
    -(bracket M) * deriv (fun x => constraint M x V p) b = 3 * V * Hubble M b := by
  rw [(constraint_deriv_b M b V p).deriv]
  unfold bracket Hubble rhoC
  field_simp [M.G_pos.ne', M.γ_pos.ne', M.lam_pos.ne', Real.pi_ne_zero]
  <;> ring

theorem constraint_deriv_V (M : Model) (b p : ℝ) {V : ℝ} (hV : 0 < V) :
    HasDerivAt (fun w => constraint M b w p)
      (-(rhoC M) * Real.sin (M.lam*b)^2 - rho V p) V := by
  have hx := ((hasDerivAt_id V).const_mul (2 : ℝ))
  have hm := (hasDerivAt_const V (p ^ 2)).div hx (by simpa using ne_of_gt hV)
  have hg := (((hasDerivAt_id V).const_mul (rhoC M)).neg).mul_const (Real.sin (M.lam*b)^2)
  apply (hg.add hm).congr_deriv
  simp only [id_eq, mul_one, zero_mul, zero_sub, rho]
  field_simp [ne_of_gt hV]
  <;> ring

/-- Connection equation valid on the constraint, with no division by H. -/
theorem b_hamilton_equation (M : Model) {b V p : ℝ} (hV : 0 < V)
    (h : constraint M b V p = 0) :
    bracket M * deriv (fun w => constraint M b w p) V =
      -(8 * Real.pi * M.G * M.γ) * rho V p := by
  rw [(constraint_deriv_V M b p hV).deriv, shell_density M hV h]
  unfold bracket
  ring

theorem hubble_deriv_b (M : Model) (b : ℝ) :
    HasDerivAt (Hubble M)
      ((Real.cos (M.lam*b)^2 - Real.sin (M.lam*b)^2) / M.γ) b := by
  have hl := (hasDerivAt_id b).const_mul M.lam
  have hs := (Real.hasDerivAt_sin (M.lam*b)).comp b hl
  have hc := (Real.hasDerivAt_cos (M.lam*b)).comp b hl
  apply ((hs.mul hc).div_const (M.γ*M.lam)).congr_deriv
  simp only [Function.comp_apply, id_eq, mul_one]
  field_simp [M.γ_pos.ne', M.lam_pos.ne']
  <;> ring

/-- Raychaudhuri at every instant of a differentiable on-shell Hamiltonian
trajectory, in particular where H=0; one does not divide by the Hubble rate. -/
theorem raychaudhuri (M : Model) {b : ℝ → ℝ} {t V p : ℝ} (hV : 0 < V)
    (h : constraint M (b t) V p = 0)
    (hb : HasDerivAt b (bracket M * deriv (fun w => constraint M (b t) w p) V) t) :
    HasDerivAt (fun s => Hubble M (b s))
      (-(8 * Real.pi * M.G) * rho V p * (1 - 2 * rho V p / rhoC M)) t := by
  rw [b_hamilton_equation M hV h] at hb
  apply ((hubble_deriv_b M (b t)).comp t hb).congr_deriv
  rw [shell_density M hV h]
  have hc : Real.cos (M.lam * b t)^2 = 1 - Real.sin (M.lam * b t)^2 := by
    linarith [Real.sin_sq_add_cos_sq (M.lam * b t)]
  rw [hc]
  have hγ := M.γ_pos.ne'
  have hρ := (rhoC_pos M).ne'
  field_simp [hγ, hρ]
  <;> ring

end
end LQG.Phenomenology.FlatFLRW

#print axioms LQG.Phenomenology.FlatFLRW.friedmann
#print axioms LQG.Phenomenology.FlatFLRW.raychaudhuri
