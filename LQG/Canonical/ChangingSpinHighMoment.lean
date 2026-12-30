import Std
/-! Squared first-arrival amplitude on the strictly raising history in the
j₁=1/2 changing-spin Hamiltonian, in κ₁=2 units. Opposite signs, phases
and the Lorentzian diagonal do not enter the geodesic product. No division
roundoff: the two naturals num/den stand for an exact, positive rational.

The boundary edge has |U₀|²=1/24. Above the wall the transition from height
k≥1 has j=(k+2)/2 and |Uₖ|²=j²(j+1)/(2j+1). Thus the edge at height k
has numerator (k+2)²(k+4), denominator 8(k+3).
-/
namespace LQG.Canonical.HighMoment
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n
theorem fac_pos (n:Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n h => exact Nat.mul_pos (by omega) h

def edgeN : Nat → Nat
  | 0 => 1
  | k+1 => (k+3)^2*(k+5)
def edgeD : Nat → Nat
  | 0 => 24
  | k+1 => 8*(k+4)
def num : Nat → Nat
  | 0 => 1
  | k+1 => num k * edgeN k
def den : Nat → Nat
  | 0 => 1
  | k+1 => den k * edgeD k

theorem den_pos (n : Nat) : 0 < den n := by
  induction n with
  | zero => decide
  | succ n h => exact Nat.mul_pos h (by cases n <;> simp [edgeD])

theorem num_pos (n : Nat) : 0 < num n := by
  induction n with
  | zero => decide
  | succ n h =>
    apply Nat.mul_pos h
    cases n with
    | zero => decide
    | succ n => exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)

/-- Exact unbounded ray coefficient. In the more usual positive index
m=n+1, its value is (m+3)((m+1)!)²/(48·8^m). -/
theorem rising (n : Nat) :
    num (n+1) * (48*8^(n+1)) = den (n+1) * ((n+4)*fac (n+2)^2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change num (n+1)*((n+3)^2*(n+5))*(48*8^(n+2)) =
      den (n+1)*(8*(n+4))*((n+5)*((n+3)*fac (n+2))^2)
    rw [Nat.pow_succ 8 (n+1), Nat.mul_pow]
    calc
      _ = (num (n+1)*(48*8^(n+1))) * ((n+3)^2*(n+5)*8) := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

/-- The final t factors alone already give a useful universal lower bound. -/
theorem fac_block (m t : Nat) : m^t ≤ fac (m+t) := by
  induction t with
  | zero => simp only [Nat.pow_zero,Nat.add_zero]; have := fac_pos m;omega
  | succ t ih =>
    change m^(t+1) ≤ (m+t+1)*fac (m+t)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) ih

/-- The exact front coefficient at some finite depth exceeds R^(2n), for
every cutoff R. The witness n is fully explicit and grows quadratically;
no limit argument and no information at negative vs positive energies are
assumed. With a spectral moment identity this obstructs compact support
of the bare-state energy distribution on either bounded interval. -/
theorem outruns_at (m R : Nat) (hm : 48 < 2*m+3) (hR : 8*R^2 ≤ m) :
    den (2*m) * R^(2*(2*m)) < num (2*m) := by
  have pos : 0 < 2*m := by omega
  have hf : m^m ≤ fac (2*m+1) := by
    have i := fac_block m m
    have j : fac (2*m) ≤ fac (2*m+1) := by
      change fac (2*m) ≤ (2*m+1)*fac (2*m)
      exact Nat.le_mul_of_pos_left _ (by omega)
    rw [show m+m=2*m by omega] at i; exact Nat.le_trans i j
  have bound : 8^(2*m)*R^(2*(2*m)) ≤ fac (2*m+1)^2 := by
    calc
      _ = (8*R^2)^(2*m) := by rw [Nat.mul_pow,←Nat.pow_mul]
      _ ≤ m^(2*m) := Nat.pow_le_pow_left hR _
      _ = (m^m)^2 := by rw [←Nat.pow_mul,show 2*m=m*2 by omega]
      _ ≤ _ := Nat.pow_le_pow_left hf 2
  have big : (48*8^(2*m))*R^(2*(2*m)) < (2*m+3)*fac (2*m+1)^2 := by
    rw [Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 48 bound)
      (Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (fac_pos _)))
  have I : num (2*m)*(48*8^(2*m))=den (2*m)*((2*m+3)*fac (2*m+1)^2) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*m≠0)
    rw [hk]; exact rising k
  apply Nat.lt_of_mul_lt_mul_right (a:=48*8^(2*m))
  calc
    _ = den (2*m)*((48*8^(2*m))*R^(2*(2*m))) := by ac_rfl
    _ < den (2*m)*((2*m+3)*fac (2*m+1)^2) :=
      Nat.mul_lt_mul_of_pos_left big (den_pos _)
    _ = _ := I.symm
theorem outruns (R : Nat) :
    ∃ n, 0<n ∧ den n * R^(2*n) < num n := by
  let m := 32+8*(R+1)^2
  have hm : 48 < 2*m+3 := by dsimp [m]; omega
  have hR : 8*R^2 ≤ m := by
    have q := Nat.pow_le_pow_left (show R ≤ R+1 by omega) 2
    dsimp [m];omega
  exact ⟨2*m,by omega,outruns_at m R hm hR⟩
#print axioms rising
#print axioms outruns
end LQG.Canonical.HighMoment
