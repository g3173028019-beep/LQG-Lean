import Std

/-! # Physical volume concentration and inverse-volume Weyl readout
For the eigenvalues of an original finite original-volume gate compressed
by the positive gravitational projector, counting above an arbitrary
threshold is controlled by the *measured* trace and variance.  The
kernel proves this for any finite gate spectrum and any linear ordered
field, and the sharp frequency crossing count on the genuine semilattice.
The actual spectral projector and its Weyl asymptotics are bound in
tr-physical-volume-weyl.md, not assumed to be a multiplication projector. -/
namespace LQG.Phenomenology.TRPhysicalVolumeWeyl
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def sumBy (f : R → R) : List R → R
  | [] => 0
  | x :: xs => f x + sumBy f xs

noncomputable def clear (t x : R) : R := by
  classical exact if t < x then 1 else 0

noncomputable def band (lo hi x : R) : R := by
  classical exact if lo ≤ x ∧ x ≤ hi then 1 else 0

/-- With no assumption that any eigenvalue is exactly zero or one,
the mass discrepancy of the thresholded spectrum is controlled by the
weighted escape probability. The two inequalities remain valid even at
threshold, where the selected gate convention is strictly above. -/
theorem gate_count (t m : R) (hm : 0 ≤ m) (ml : m ≤ t) (mr : m ≤ 1-t)
    (xs : List R) (spectrum : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    m*(sumBy (clear t) xs - sumBy id xs) ≤ sumBy (fun x => x*(1-x)) xs ∧
    m*(sumBy id xs - sumBy (clear t) xs) ≤ sumBy (fun x => x*(1-x)) xs := by
  classical
  induction xs with
  | nil => simp [sumBy]; grind
  | cons x xs ih =>
    have hx:=spectrum x (by simp)
    have tail:=ih (by intro y h; exact spectrum y (by simp [h]))
    have h1 : 0 ≤ 1-x := by grind
    have h2:=OrderedRing.mul_nonneg hx.1 h1
    by_cases yes : t<x
    · have mx : m≤x := by grind
      have a:=OrderedRing.mul_le_mul_of_nonneg_right mx h1
      have b:=OrderedRing.mul_nonneg hm h1
      simp only [sumBy, id_eq]
      simp [clear, yes] at *
      grind
    · have mx : m≤1-x := by grind
      have a:=OrderedRing.mul_le_mul_of_nonneg_left mx hx.1
      have b:=OrderedRing.mul_nonneg hm hx.1
      simp only [sumBy, id_eq]
      simp [clear, yes] at *
      grind

/-- Transition eigenvalues (captured with neither near-certainty nor
near-zero probability) require a definite escape per state. -/
theorem unstable_count (lo hi : R) (hl : 0 ≤ lo) (hh : hi ≤ 1)
    (xs : List R) (spectrum : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    lo*(1-hi)*sumBy (band lo hi) xs ≤ sumBy (fun x => x*(1-x)) xs := by
  classical
  induction xs with
  | nil => simp [sumBy]; grind
  | cons x xs ih =>
    have hx:=spectrum x (by simp)
    have tail:=ih (by intro y h; exact spectrum y (by simp [h]))
    have h1 : 0 ≤ 1-x := by grind
    have h2:=OrderedRing.mul_nonneg hx.1 h1
    by_cases k : lo≤x ∧ x≤hi
    · have h0 : 0≤1-hi := by grind
      have a:=OrderedRing.mul_le_mul_of_nonneg_right k.1 h0
      have t : 1-hi≤1-x := by grind
      have b:=OrderedRing.mul_le_mul_of_nonneg_left t hx.1
      simp [sumBy, band, k] at *
      grind
    · simp [sumBy, band, k] at *
      grind

/-- Exactly the last min(r,M) sites of the original n=1,…,M window
escape after an upward shift r. In particular the logarithmic crossing
estimate does not erroneously count the folded zero-volume ket. -/
theorem semilattice_crossing (M r n : Nat) (positive : 0<n) :
    (n≤M ∧ M<n+r ↔ M-r<n ∧ n≤M) ∧ M-(M-r)=min M r := by omega
end LQG.Phenomenology.TRPhysicalVolumeWeyl
#print axioms LQG.Phenomenology.TRPhysicalVolumeWeyl.gate_count
#print axioms LQG.Phenomenology.TRPhysicalVolumeWeyl.unstable_count
#print axioms LQG.Phenomenology.TRPhysicalVolumeWeyl.semilattice_crossing
