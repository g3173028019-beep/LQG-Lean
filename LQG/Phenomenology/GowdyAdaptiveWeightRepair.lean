import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact occupation-adaptive scalar multiplier of the original scheme-A
Gowdy conjugate operator. Includes uniform adjacent differences directly
on the volume lattice, derivative identity, and the actual inverse-volume
weighted matter bound used in the first and second commutator proof. -/
namespace LQG.Phenomenology.GowdyAdaptiveWeightRepair
open scoped Topology
set_option maxHeartbeats 500000

noncomputable def t (x E : ℝ) : ℝ := x/(1+E)^3
noncomputable def w (x E : ℝ) : ℝ := Real.log (1+t x E)
noncomputable def g (x E : ℝ) : ℝ := t x E/(1+t x E)
noncomputable def m (κ ε x E : ℝ) : ℝ := κ*(ε+2*(x-1))^(2/3:ℝ)/x*E

lemma t_pos {x E : ℝ} (hx : 0 < x) (hE : 0 ≤ E) : 0 < t x E := by
  unfold t
  positivity

theorem actual_w_g_bounds (x E : ℝ) (hx : 1 ≤ x) (hE : 0 ≤ E) :
    0 ≤ w x E ∧ 0 ≤ g x E ∧ g x E ≤ w x E ∧ w x E ≤ 1+Real.log x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have ht := t_pos hx0 hE
  have hD : 1 ≤ (1+E)^3 := one_le_pow₀ (by linarith)
  have htx : t x E ≤ x := by
    unfold t
    apply (div_le_iff₀ (by positivity : 0 < (1+E)^3)).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hD hx0.le
  refine ⟨Real.log_nonneg (by linarith), by unfold g; positivity, ?_, ?_⟩
  · have hl := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1+t x E)
    unfold g w
    convert hl using 1
    field_simp [(by linarith : 1+t x E ≠ 0)]
    <;> ring
  · unfold w
    calc
      Real.log (1+t x E) ≤ Real.log (2*x) :=
        Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ 1+Real.log x := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

/-- The exact relative logarithmic derivative used to build J_w. -/
theorem actual_w_derivative (x E : ℝ) (hx : 0 < x) (hE : 0 ≤ E) :
    HasDerivAt (fun y : ℝ => w y E) (1/((1+E)^3+x)) x := by
  let D : ℝ := (1+E)^3
  have hD : 0 < D := by dsimp [D]; positivity
  have hlin : HasDerivAt (fun y : ℝ => 1+y/D) (1/D) x := by
    exact ((hasDerivAt_id x).div_const D).const_add 1
  have hlog := hlin.log (ne_of_gt (by positivity : 0 < 1+x/D))
  change HasDerivAt (fun y : ℝ => Real.log (1+y/D)) _ x
  convert hlog using 1 <;> dsimp [D] at *
  field_simp
  <;> ring

theorem actual_relative_derivative (x E : ℝ) (hx : 0 < x) (hE : 0 ≤ E) :
    x * deriv (fun y : ℝ => w y E) x = g x E := by
  rw [(actual_w_derivative x E hx hE).deriv]
  unfold g t
  field_simp [show (1+E)^3 ≠ 0 by positivity, show (1+E)^3+x ≠ 0 by positivity]
  <;> ring

/-- Exact one-step logarithmic current on the original x=n+1 lattice. -/
theorem actual_w_first_difference (x E : ℝ) (hx : 0 < x) (hE : 0 ≤ E) :
    w (x+1) E-w x E = Real.log (1+1/((1+E)^3+x)) := by
  let D : ℝ := (1+E)^3
  have hD : 0 < D := by dsimp [D]; positivity
  have hu : 0 < D+x := by positivity
  change Real.log (1+(x+1)/D)-Real.log (1+x/D) = Real.log (1+1/(D+x))
  have heq : 1+(x+1)/D = (1+x/D)*(1+1/(D+x)) := by
    field_simp [hD.ne',hu.ne']
    <;> ring
  rw [heq, Real.log_mul (by positivity : 1+x/D ≠ 0) (by positivity : 1+1/(D+x) ≠ 0)]
  ring

theorem actual_w_first_difference_bound (x E : ℝ) (hx : 0 < x) (hE : 0 ≤ E) :
    0 ≤ w (x+1) E-w x E ∧ w (x+1) E-w x E ≤ 1/x := by
  rw [actual_w_first_difference x E hx hE]
  have hD : 0 < (1+E)^3 := by positivity
  refine ⟨Real.log_nonneg (by linarith [show 0 ≤ 1/((1+E)^3+x) by positivity]), ?_⟩
  exact (Real.log_one_add_le_self (by linarith [show 0 ≤ 1/((1+E)^3+x) by positivity])).trans
    (one_div_le_one_div_of_le hx (by linarith))

/-- Exact absolute second neighbor difference; its inverse-square
bound is uniform in E, with the original t=x/(1+E)^3 multiplier. -/
theorem actual_w_second_difference_bound (x E : ℝ) (hx : 0 < x) (hE : 0 ≤ E) :
    |w (x+2) E-2*w (x+1) E+w x E| ≤ 1/x^2 := by
  let u := (1+E)^3+x
  have hu : 0 < u := by dsimp [u]; positivity
  have hux : x ≤ u := by dsimp [u]; linarith [show 0 ≤ (1+E)^3 by positivity]
  have h₁ := actual_w_first_difference x E hx hE
  have h₂ := actual_w_first_difference (x+1) E (by linarith) hE
  have h₂' : w (x+2) E-w (x+1) E = Real.log (1+1/(u+1)) := by
    have he1 : x+1+1 = x+2 := by ring
    have he2 : (1+E)^3+(x+1) = u+1 := by dsimp [u]; ring
    simpa only [he1, he2] using h₂
  have h₁' : w (x+1) E-w x E = Real.log (1+1/u) := h₁
  have heq : 1+1/u = (1+1/(u+1))*(1+1/(u*(u+2))) := by
    field_simp [hu.ne', show u+1 ≠ 0 by positivity, show u+2 ≠ 0 by positivity]
    <;> ring
  have hlog : Real.log (1+1/u) = Real.log (1+1/(u+1)) + Real.log (1+1/(u*(u+2))) := by
    rw [heq, Real.log_mul (by positivity) (by positivity)]
  have hd : w (x+2) E-2*w (x+1) E+w x E = -Real.log (1+1/(u*(u+2))) := by linarith
  rw [hd, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith [show 0 ≤ 1/(u*(u+2)) by positivity]))]
  apply (Real.log_one_add_le_self (by linarith [show 0 ≤ 1/(u*(u+2)) by positivity])).trans
  apply one_div_le_one_div_of_le (sq_pos_of_pos hx)
  calc
    x^2 ≤ u*u := by nlinarith
    _ ≤ u*(u+2) := by nlinarith

/-- The actual uniform adaptive logarithmic power estimate for t>0.
The two exponents required by the original C² proof are a=1/3 (one
matter factor) and a=2/3 (its square). -/
theorem log_power_inverse_bound (j : ℕ) (a : ℝ)
    (hj : 0 < j) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T →
      Real.log (1+T)^j * T^(-a) ≤ C := by
  let e := a/(j : ℝ)
  have hjR : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have he : 0 < e := div_pos ha hjR
  let B := ((2:ℝ)^e/e)^j
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨1+B, by linarith, ?_⟩
  intro T hT
  have hl0 : 0 ≤ Real.log (1+T) := Real.log_nonneg (by linarith)
  have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
  by_cases hsmall : T ≤ 1
  · calc
      Real.log (1+T)^j*T^(-a) ≤ T^j*T^(-a) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hl0 (Real.log_one_add_le_self (by linarith)) j)
          (Real.rpow_nonneg hT.le _)
      _ = T^((j : ℝ)-a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hT]
        congr 1 <;> ring
      _ ≤ 1 := Real.rpow_le_one hT.le hsmall (by linarith)
      _ ≤ 1+B := by linarith
  · have hlog : Real.log (1+T) ≤ ((2:ℝ)^e/e)*T^e := by
      calc
        Real.log (1+T) ≤ (1+T)^e/e := Real.log_le_rpow_div (by positivity) he
        _ ≤ (2*T)^e/e :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) he.le) he.le
        _ = ((2:ℝ)^e/e)*T^e := by rw [Real.mul_rpow (by norm_num) hT.le]; ring
    have hp : (T^e)^j = T^a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
      congr 1
      dsimp [e]
      field_simp [hjR.ne']
    have hmul : T^a*T^(-a) = 1 := by rw [← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero]
    calc
      Real.log (1+T)^j*T^(-a) ≤ (((2:ℝ)^e/e)*T^e)^j*T^(-a) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl0 hlog j) (Real.rpow_nonneg hT.le _)
      _ = B := by rw [mul_pow,hp,mul_assoc,hmul,mul_one]
      _ ≤ 1+B := by linarith

/-- Original adaptive relative matter scaling, without a Fock occupation
cutoff. -/
theorem actual_t_inverse_third (x E : ℝ) (hx : 0 < x) (hE : 0 ≤ E) :
    (t x E)^(-1/3:ℝ) = (1+E)*x^(-1/3:ℝ) := by
  rw [t, Real.div_rpow hx.le (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity),
    show ((3:ℕ):ℝ)*(-1/3) = (-1:ℝ) by norm_num,
    Real.rpow_neg_one, div_inv_eq_mul]
  ring

/-- Source volume matter coefficient A_n/x times the actual free energy.
The actual positive triad sublattice has ε∈(0,2]; κ is its fixed constant. -/
theorem actual_m_upper (κ ε x E : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 2)
    (hx : 1 ≤ x) (hE : 0 ≤ E) :
    m κ ε x E ≤ (κ*2^(2/3:ℝ))*(t x E)^(-1/3:ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb : 0 ≤ ε+2*(x-1) := by linarith
  have hA := Real.rpow_le_rpow hb (show ε+2*(x-1) ≤ 2*x by linarith)
    (by norm_num : 0 ≤ (2/3:ℝ))
  have hxp : x^(2/3:ℝ)/x = x^(-1/3:ℝ) := by
    calc
      x^(2/3:ℝ)/x = x^(2/3:ℝ)/x^(1:ℝ) := by rw [Real.rpow_one]
      _ = x^(-1/3:ℝ) := by rw [← Real.rpow_sub hx0]; congr 1 <;> ring
  calc
    m κ ε x E ≤ κ*(2*x)^(2/3:ℝ)/x*E := by
      unfold m
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hκ) hx0.le) hE
    _ = (κ*2^(2/3:ℝ))*x^(-1/3:ℝ)*E := by
      rw [Real.mul_rpow (by norm_num) hx0.le, ← hxp]
      ring
    _ ≤ (κ*2^(2/3:ℝ))*x^(-1/3:ℝ)*(1+E) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (mul_nonneg hκ (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg hx0.le _))
    _ = (κ*2^(2/3:ℝ))*(t x E)^(-1/3:ℝ) := by
      rw [actual_t_inverse_third x E hx0 hE]
      ring

/-- Uniform in both volume and occupation: every required w^j M product
is bounded using the original scalar triad coefficient, not a postulated
bounded occupation multiplier. -/
theorem original_w_power_m_bounded (κ ε : ℝ) (j : ℕ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 2) (hj : 0 < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x E : ℝ, 1 ≤ x → 0 ≤ E →
      w x E ^ j * m κ ε x E ≤ C := by
  obtain ⟨B,hB,hlog⟩ := log_power_inverse_bound j (1/3) hj (by norm_num) (by norm_num)
  have hk : 0 ≤ κ*2^(2/3:ℝ) := mul_nonneg hκ (Real.rpow_nonneg (by norm_num) _)
  refine ⟨(κ*2^(2/3:ℝ))*B, mul_nonneg hk hB.le, ?_⟩
  intro x E hx hE
  have hw := (actual_w_g_bounds x E hx hE).1
  have hwb : w x E ^ j * (t x E)^(-1/3:ℝ) ≤ B := by
    unfold w
    rw [show (-1/3:ℝ) = -(1/3:ℝ) by ring]
    exact hlog (t x E) (t_pos (zero_lt_one.trans_le hx) hE)
  calc
    w x E ^ j * m κ ε x E ≤ w x E ^ j*((κ*2^(2/3:ℝ))*(t x E)^(-1/3:ℝ)) :=
      mul_le_mul_of_nonneg_left (actual_m_upper κ ε x E hκ hε hε' hx hE) (pow_nonneg hw _)
    _ = (κ*2^(2/3:ℝ))*(w x E ^ j*(t x E)^(-1/3:ℝ)) := by ring
    _ ≤ (κ*2^(2/3:ℝ))*B :=
      mul_le_mul_of_nonneg_left hwb hk

#print axioms actual_w_g_bounds
#print axioms actual_w_derivative
#print axioms actual_relative_derivative
#print axioms actual_w_first_difference_bound
#print axioms actual_w_second_difference_bound
#print axioms log_power_inverse_bound
#print axioms actual_m_upper
#print axioms original_w_power_m_bounded
end LQG.Phenomenology.GowdyAdaptiveWeightRepair
