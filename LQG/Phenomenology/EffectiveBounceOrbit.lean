import LQG.Phenomenology.FlatFLRWHamiltonian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact proper- and scalar-time orbit of the reduced effective Hamiltonian
We construct b(t), V(t), φ(t) explicitly, verify the constraint and Hamilton
equations through t=tB, and eliminate proper time without losing either side
of the bounce. The massless scalar momentum is nonzero; no calibrated clock
orientation or sign convention for p is assumed.
-/

namespace LQG.Phenomenology.FlatFLRW

noncomputable section

def tau (M : Model) : ℝ := M.γ * M.lam / 3
def minVolume (M : Model) (p : ℝ) : ℝ := |p| / Real.sqrt (2 * rhoC M)
def scaledTime (M : Model) (tB t : ℝ) : ℝ := (t - tB) / tau M
def stretch (x : ℝ) : ℝ := Real.sqrt (1+x^2)
def orbitV (M : Model) (p tB t : ℝ) : ℝ :=
  minVolume M p * stretch (scaledTime M tB t)
def orbitB (M : Model) (tB t : ℝ) : ℝ :=
  (Real.pi / 2 - Real.arctan (scaledTime M tB t)) / M.lam
def orbitPhi (M : Model) (p φB tB t : ℝ) : ℝ :=
  φB + (p * tau M / minVolume M p) * Real.arsinh (scaledTime M tB t)

theorem tau_pos (M : Model) : 0 < tau M :=
  div_pos (mul_pos M.γ_pos M.lam_pos) (by norm_num)

theorem minVolume_pos (M : Model) {p : ℝ} (hp : p ≠ 0) : 0 < minVolume M p :=
  div_pos (abs_pos.mpr hp) (Real.sqrt_pos.2 (by have := rhoC_pos M; positivity))

theorem minVolume_sq (M : Model) (p : ℝ) :
    (minVolume M p)^2 = p^2 / (2*rhoC M) := by
  rw [minVolume, div_pow, sq_abs, Real.sq_sqrt (by have := rhoC_pos M; positivity)]

theorem stretch_pos (x : ℝ) : 0 < stretch x := Real.sqrt_pos.2 (by positivity)
theorem stretch_sq (x : ℝ) : (stretch x)^2 = 1 + x^2 := Real.sq_sqrt (by positivity)

theorem orbit_sincos (M : Model) (tB t : ℝ) :
    Real.sin (M.lam * orbitB M tB t) = 1 / stretch (scaledTime M tB t) ∧
    Real.cos (M.lam * orbitB M tB t) = scaledTime M tB t / stretch (scaledTime M tB t) := by
  have hb : M.lam * orbitB M tB t = Real.pi / 2 - Real.arctan (scaledTime M tB t) := by
    unfold orbitB
    field_simp [M.lam_pos.ne']
  simp only [hb, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan, stretch, and_self]

theorem orbit_density (M : Model) {p : ℝ} (hp : p ≠ 0) (tB t : ℝ) :
    rho (orbitV M p tB t) p = rhoC M / (1 + scaledTime M tB t ^ 2) := by
  rw [rho, orbitV, mul_pow, minVolume_sq, stretch_sq]
  field_simp [hp, (rhoC_pos M).ne']
  <;> ring

theorem orbit_on_shell (M : Model) {p : ℝ} (hp : p ≠ 0) (tB t : ℝ) :
    constraint M (orbitB M tB t) (orbitV M p tB t) p = 0 := by
  have hv : 0 < orbitV M p tB t := mul_pos (minVolume_pos M hp) (stretch_pos _)
  have hr : rho (orbitV M p tB t) p =
      rhoC M * Real.sin (M.lam * orbitB M tB t)^2 := by
    rw [orbit_density M hp, (orbit_sincos M tB t).1, div_pow, stretch_sq]
    ring
  unfold rho at hr
  unfold constraint
  field_simp [hv.ne'] at hr ⊢
  nlinarith

theorem scaledTime_deriv (M : Model) (tB t : ℝ) :
    HasDerivAt (scaledTime M tB) (1 / tau M) t :=
  ((hasDerivAt_id t).sub_const tB).div_const (tau M)

theorem stretch_deriv (x : ℝ) :
    HasDerivAt stretch (x / stretch x) x := by
  have h0 : 0 < 1+x^2 := by positivity
  have hq := ((hasDerivAt_id x).pow 2).const_add (1 : ℝ)
  apply ((Real.hasDerivAt_sqrt h0.ne').comp x hq).congr_deriv
  simp only [id_eq, Nat.cast_ofNat, mul_one, pow_one, stretch]
  ring

/-- The volume trajectory satisfies the actual ∂b Hamilton equation. -/
theorem orbitV_hamiltonian (M : Model) (p tB t : ℝ) :
    HasDerivAt (orbitV M p tB)
      (-(bracket M) * deriv (fun b => constraint M b (orbitV M p tB t) p) (orbitB M tB t)) t := by
  rw [volume_hamilton_equation, Hubble, (orbit_sincos M tB t).1, (orbit_sincos M tB t).2]
  apply (((stretch_deriv _).comp t (scaledTime_deriv M tB t)).const_mul (minVolume M p)).congr_deriv
  unfold orbitV tau
  field_simp [(stretch_pos _).ne', M.γ_pos.ne', M.lam_pos.ne']
  <;> ring

/-- The connection trajectory satisfies the actual ∂V Hamilton equation. -/
theorem orbitB_hamiltonian (M : Model) {p : ℝ} (hp : p ≠ 0) (tB t : ℝ) :
    HasDerivAt (orbitB M tB)
      (bracket M * deriv (fun V => constraint M (orbitB M tB t) V p) (orbitV M p tB t)) t := by
  have hv : 0 < orbitV M p tB t := mul_pos (minVolume_pos M hp) (stretch_pos _)
  rw [b_hamilton_equation M hv (orbit_on_shell M hp tB t), orbit_density M hp]
  have ha := (Real.hasDerivAt_arctan _).comp t (scaledTime_deriv M tB t)
  apply (((hasDerivAt_const t (Real.pi/2)).sub ha).div_const M.lam).congr_deriv
  unfold tau rhoC
  have hq : 0 < 1 + (scaledTime M tB t)^2 := by positivity
  field_simp [hq.ne', M.G_pos.ne', M.lam_pos.ne', M.γ_pos.ne', Real.pi_ne_zero]
  <;> ring

/-- Scalar momentum is constant since C is independent of φ. Its conjugate
clock satisfies φ̇=p/V, with sign inherited from p. -/
theorem orbitPhi_hamiltonian (M : Model) {p : ℝ} (hp : p ≠ 0) (φB tB t : ℝ) :
    HasDerivAt (orbitPhi M p φB tB) (p / orbitV M p tB t) t := by
  have ha := (Real.hasDerivAt_arsinh _).comp t (scaledTime_deriv M tB t)
  apply ((ha.const_mul (p * tau M / minVolume M p)).const_add φB).congr_deriv
  change _ * ((stretch _)⁻¹ * _) = _
  unfold orbitV
  field_simp [(minVolume_pos M hp).ne', (stretch_pos _).ne', (tau_pos M).ne']

/-- No proper-time sign is lost in going to the relational clock. -/
theorem orbit_deparametrized (M : Model) {p : ℝ} (hp : p ≠ 0) (φB tB t : ℝ) :
    orbitV M p tB t = minVolume M p * Real.cosh
      ((minVolume M p / (p*tau M)) * (orbitPhi M p φB tB t - φB)) := by
  have he : (minVolume M p / (p*tau M)) * (orbitPhi M p φB tB t - φB) =
      Real.arsinh (scaledTime M tB t) := by
    unfold orbitPhi
    field_simp [hp, (tau_pos M).ne', (minVolume_pos M hp).ne']
    <;> ring
  rw [he, Real.cosh_arsinh]
  rfl

theorem scalar_clock_rate_sq (M : Model) {p : ℝ} (hp : p ≠ 0) :
    (minVolume M p / (p * tau M))^2 = 12 * Real.pi * M.G := by
  rw [div_pow, minVolume_sq, tau, rhoC]
  field_simp [hp, M.G_pos.ne', M.γ_pos.ne', M.lam_pos.ne', Real.pi_ne_zero]
  <;> ring

/-- No second critical-density hit: strict below ρc away from tB, and the
unique proper-time volume minimum occurs at that same instant. -/
theorem unique_effective_bounce (M : Model) {p : ℝ} (hp : p ≠ 0) (tB : ℝ) :
    rho (orbitV M p tB tB) p = rhoC M ∧ orbitV M p tB tB = minVolume M p ∧
    ∀ t ≠ tB, rho (orbitV M p tB t) p < rhoC M ∧ orbitV M p tB tB < orbitV M p tB t := by
  have hz : scaledTime M tB tB = 0 := by simp [scaledTime]
  have hv : orbitV M p tB tB = minVolume M p := by simp [orbitV, hz, stretch]
  refine ⟨by simp [orbit_density M hp, hz], hv, ?_⟩
  intro t ht
  have hx : scaledTime M tB t ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht) (tau_pos M).ne'
  have hs : 0 < (scaledTime M tB t)^2 := sq_pos_of_ne_zero hx
  constructor
  · rw [orbit_density M hp]
    exact div_lt_self (rhoC_pos M) (by linarith)
  · rw [hv, orbitV]
    have h : 1 < stretch (scaledTime M tB t) := by
      have := stretch_sq (scaledTime M tB t)
      have := stretch_pos (scaledTime M tB t)
      nlinarith
    simpa using (mul_lt_mul_of_pos_left h (minVolume_pos M hp))

end
end LQG.Phenomenology.FlatFLRW

#print axioms LQG.Phenomenology.FlatFLRW.orbitB_hamiltonian
#print axioms LQG.Phenomenology.FlatFLRW.orbit_deparametrized
#print axioms LQG.Phenomenology.FlatFLRW.unique_effective_bounce
