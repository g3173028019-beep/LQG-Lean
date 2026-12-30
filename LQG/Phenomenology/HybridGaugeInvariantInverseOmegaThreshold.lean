import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridGaugeInvariantInverseOmegaThreshold

/-! Rational reduced-column identities for the original ε=4 Ω₀²
operator of 1503.03907, (58),(59),(61c). The physical spectral measure,
Hilbert-space domains and positive form completion are analytic in
the companion note; this is their exact finite-source cancellation. -/
def H : Nat → Rat
  | 0 => 0
  | n+1 => H n + 1/(2*(n:Rat)+1)

theorem flux (n : Nat) :
    (2*(n:Rat)+1)*(H (n+1)-H n)=1 := by
  have h : 0≤(n:Rat) := Rat.natCast_nonneg
  have inv := Rat.mul_inv_cancel (2*(n:Rat)+1) (by grind)
  change (2*(n:Rat)+1)*(H n+1/(2*(n:Rat)+1)-H n)=1
  grind

/-- Exact Green pairing of the threshold regular column against each
actual kinetic column, including the first physical volume n=1. -/
theorem kinetic_threshold_annihilation (n : Nat) :
    4*((n:Rat)+1)*H (n+1) -
      (2*(n:Rat)+1)*H n - (2*(n:Rat)+3)*H (n+2)=0 := by
  have lo := flux n
  have hi := flux (n+1)
  simp only [Rat.natCast_add] at hi
  grind

def charge : List (Nat × Rat) → Rat
  | [] => 0
  | t::ts => t.2 * H t.1 + charge ts

theorem charge_append (s t : List (Nat × Rat)) :
    charge (s++t)=charge s+charge t := by
  induction s with
  | nil => simp [charge] <;> grind
  | cons v vs ih => simp [charge,ih] <;> grind

/-- n+1 is the actual source volume; the omitted zero-volume row has
H(0)=0. r includes all physical factors and the √m rescaling.
The potential entry remains separately at the source volume. -/
def massiveColumn (n : Nat) (r p : Rat) : List (Nat × Rat) :=
  [(n+1,4*((n:Rat)+1)*r-p),(n,-(2*(n:Rat)+1)*r),
    (n+2,-(2*(n:Rat)+3)*r)]

theorem massive_column_charge (n : Nat) (r p : Rat) :
    charge (massiveColumn n r p) = -p*H (n+1) := by
  have h := kinetic_threshold_annihilation n
  simp only [massiveColumn,charge]
  grind

def coupledSource : List (Nat × Rat × Rat) → List (Nat × Rat)
  | [] => []
  | t::ts => massiveColumn t.1 t.2.1 t.2.2 ++ coupledSource ts

def potentialCharge : List (Nat × Rat × Rat) → Rat
  | [] => 0
  | t::ts => t.2.2*H (t.1+1)+potentialCharge ts

/-- No choice of finite kinetic source weights removes the genuine
mass potential's threshold charge. Only potential-neutral input does. -/
theorem coupled_charge (s : List (Nat × Rat × Rat)) :
    charge (coupledSource s) = -potentialCharge s := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    simp only [coupledSource,charge_append,massive_column_charge,ih,
      potentialCharge]
    grind

/-- The inverse quadratic-form kernel gives a constant χ-tail equal
to the threshold charge, not an arbitrary absorbing right boundary. -/
def greenResponse (n : Nat) : List (Nat × Rat) → Rat
  | [] => 0
  | t::ts => t.2*H (min n t.1)+greenResponse n ts

theorem green_tail (n : Nat) (s : List (Nat × Rat))
    (outside : ∀ t ∈ s, t.1 ≤ n) :
    greenResponse n s = charge s := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    have h := outside t (by simp)
    have ht : ∀ u ∈ ts, u.1 ≤ n := fun u hu => outside u (by simp [hu])
    simp only [greenResponse,charge,Nat.min_eq_right h,ih ht]

theorem massive_tail (n : Nat) (s : List (Nat × Rat × Rat))
    (outside : ∀ t ∈ coupledSource s, t.1≤n) :
    greenResponse n (coupledSource s) = -potentialCharge s := by
  rw [green_tail n (coupledSource s) outside,coupled_charge]

theorem explicit_neutral_pair (r1 r2 : Rat) :
    potentialCharge [(0,r1,4),(1,r2,-3)]=0 := by
  simp only [potentialCharge]
  have h1 : H 1=1 := by decide +kernel
  have h2 : H 2=4/3 := by decide +kernel
  rw [h1,h2]
  grind

theorem exact_first_volume_charge (r p : Rat) :
    charge (massiveColumn 0 r p) = -p := by
  rw [massive_column_charge]
  have h : H 1=1 := by decide +kernel
  rw [h]
  grind

#print axioms kinetic_threshold_annihilation
#print axioms coupled_charge
#print axioms massive_tail
end LQG.Phenomenology.HybridGaugeInvariantInverseOmegaThreshold
