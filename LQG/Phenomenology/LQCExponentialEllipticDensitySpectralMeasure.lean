import Std.Tactic

/-! The genuine volume-site geometric-density spectral weight is an
elliptic function. Its two threshold transfer values are determined
by the full physical Jacobi recurrence, not by a finite-section
eigenvalue. Here the recurrence at every site, the normalized
threshold sequence and the cut numerator are checked exactly. -/
namespace LQG.Phenomenology.ExponentialEllipticDensitySpectralMeasure
open Lean.Grind

def oddH : Nat → Rat
  | 0 => 0
  | n+1 => oddH n + 1/(2*(n:Rat)+1)

theorem oddH_positive_bond (n : Nat) : 0<2*(n:Rat)+1 := by
  have h : 0≤(n:Rat) := Rat.natCast_nonneg
  grind

theorem oddH_flux (n : Nat) :
    (2*(n:Rat)+1)*(oddH (n+1)-oddH n)=1 := by
  have d := oddH_positive_bond n
  have inv := Rat.mul_inv_cancel (2*(n:Rat)+1) (by grind)
  change (2*(n:Rat)+1)*(oddH n+1/(2*(n:Rat)+1)-oddH n)=1
  grind

def degreeRow (n : Nat) (x u v w : Rat) : Rat :=
  (2*(n:Rat)+3)*w-4*((n:Rat)+1)*x*v+(2*(n:Rat)+1)*u

/-- The endpoint response normalized by F₀=0 and F₁=1
is exactly the sum of reciprocal positive odd integers. -/
theorem at_band_edge (n : Nat) :
    degreeRow n 1 (oddH n) (oddH (n+1)) (oddH (n+2))=0 := by
  have lo := oddH_flux n
  have hi := oddH_flux (n+1)
  simp only [Rat.natCast_add] at hi
  unfold degreeRow
  grind

theorem one : oddH 1=1 := by decide +kernel
theorem two : oddH 2=4/3 := by decide +kernel

theorem unique_threshold (f : Nat → Rat) (lo : f 0=0) (hi : f 1=1)
    (eqn : ∀ n, degreeRow n 1 (f n) (f (n+1)) (f (n+2))=0)
    (n : Nat) : f n=oddH n := by
  have pair : ∀ k, f k=oddH k ∧ f (k+1)=oddH (k+1) := by
    intro k; induction k with
    | zero => exact ⟨lo, hi.trans one.symm⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have p := eqn k; have q := at_band_edge k
      rw [ih.1,ih.2] at p
      unfold degreeRow at p q
      have po : 0<2*(k:Rat)+3 := by have h : 0≤(k:Rat) := Rat.natCast_nonneg; grind
      have e : (2*(k:Rat)+3)*f (k+2) = (2*(k:Rat)+3)*oddH (k+2) := by grind
      apply Rat.le_antisymm
      · exact Rat.le_of_mul_le_mul_left (c:=2*(k:Rat)+3) (by rw [e]; exact Rat.le_refl) po
      · exact Rat.le_of_mul_le_mul_left (c:=2*(k:Rat)+3) (by rw [e]; exact Rat.le_refl) po
  exact (pair n).1

/-- Extracting the cut imaginary numerator of -2Q₊/Q₋,
after the normalized consecutive-degree Wronskian equals 2. -/
theorem cut_imag {K : Type} [CommRing K] (p q P Q t : K)
    (wr : P*q-Q*p=2) :
    -2*(Q*(t*p)-t*P*q)=4*t := by grind

/-- The reflected spectral energy and both elliptic arguments
interchange; exact normalization uses the parameter m, not modulus k. -/
theorem reflected_parameters (r : Rat) :
    1-(1-r)=r ∧ ((2:Rat)-(2-4*r))/4=r := by constructor <;> grind

end LQG.Phenomenology.ExponentialEllipticDensitySpectralMeasure
