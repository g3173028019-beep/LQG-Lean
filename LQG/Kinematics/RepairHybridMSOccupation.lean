import LQG.Kinematics.RepairDiagonalGraphLimit
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Actual scalar MS occupation representation on the spatial three-torus,
as used in the fixed-background published alternate diagonal Hamiltonian.
The wave numbers are 2π|n|/l₀ for nonzero integer lattice modes. A real
sine/cosine pair can be labelled by the two opposite signed lattice modes.
No mode/particle cutoff is imposed. The analytic background solution supplies
the uniform positive frequency comparison; here the full occupation energy
and maximal operator domain consequences are checked. -/
noncomputable section
namespace LQG.Kinematics.RepairHybridMSOccupation
open LQG.Kinematics.Diagonal
open scoped InnerProductSpace LinearPMap BigOperators

abbrev Mode := {n : Fin 3 → ℤ // n ≠ 0}
abbrev Occupation := Mode →₀ ℕ
abbrev Fock := lp (fun _ : Occupation => ℂ) 2

def occupationBasis : HilbertBasis Occupation ℂ Fock :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

def waveNumber (l₀ : ℝ) (k : Mode) : ℝ :=
  (2*Real.pi/l₀)*Real.sqrt (∑ i : Fin 3, ((k.val i : ℤ) : ℝ)^2)

theorem waveNumber_nonneg (l₀ : ℝ) (hl : 0 < l₀) (k : Mode) :
    0 ≤ waveNumber l₀ k := by
  unfold waveNumber
  positivity

/-- Each occupation has finite support, but the Hilbert space includes
all occupations, of arbitrarily high energy and particle number. -/
def energy (ω : Mode → ℝ) (n : Occupation) : ℝ :=
  n.sum (fun k m => ω k * (m : ℝ))

theorem energy_nonneg (ω : Mode → ℝ) (hω : ∀ k, 0 ≤ ω k) (n : Occupation) :
    0 ≤ energy ω n := by
  unfold energy Finsupp.sum
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hω k) (Nat.cast_nonneg _)

theorem energy_upper (ω Ω : Mode → ℝ) (B : ℝ)
    (h : ∀ k, Ω k ≤ B*ω k) (n : Occupation) :
    energy Ω n ≤ B*energy ω n := by
  unfold energy Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  calc
    Ω k*(n k : ℝ) ≤ (B*ω k)*(n k : ℝ) :=
      mul_le_mul_of_nonneg_right (h k) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem energy_lower (ω Ω : Mode → ℝ) (a : ℝ)
    (h : ∀ k, a*ω k ≤ Ω k) (n : Occupation) :
    a*energy ω n ≤ energy Ω n := by
  unfold energy Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  calc
    a*(ω k*(n k : ℝ)) = (a*ω k)*(n k : ℝ) := by ring
    _ ≤ Ω k*(n k : ℝ) :=
      mul_le_mul_of_nonneg_right (h k) (Nat.cast_nonneg _)

def freeHamiltonian (l₀ : ℝ) : Fock →ₗ.[ℂ] Fock :=
  op occupationBasis (energy (waveNumber l₀))

def diagonalHamiltonian (Ω : Mode → ℝ) : Fock →ₗ.[ℂ] Fock :=
  op occupationBasis (energy Ω)

theorem full_occupation_selfadjoint (Ω : Mode → ℝ) :
    IsSelfAdjoint (diagonalHamiltonian Ω) :=
  selfAdjoint occupationBasis (energy Ω)

/-- This is the actual maximal unbounded operator domain on the entire
occupation-amplitude Hilbert space, under the regular-background
frequency comparison obtained from the published Riccati solution. -/
theorem full_occupation_domain (l₀ : ℝ) (hl : 0 < l₀) (Ω : Mode → ℝ)
    (a B : ℝ) (ha : 0 < a)
    (lo : ∀ k, a*waveNumber l₀ k ≤ Ω k)
    (hi : ∀ k, Ω k ≤ B*waveNumber l₀ k) :
    (diagonalHamiltonian Ω).domain = (freeHamiltonian l₀).domain := by
  have hω := waveNumber_nonneg l₀ hl
  have hΩ (k : Mode) : 0 ≤ Ω k :=
    (mul_nonneg ha.le (hω k)).trans (lo k)
  apply domains_of_comparable_weights occupationBasis (energy (waveNumber l₀))
    (energy Ω) B a⁻¹
  · intro n
    rw [Real.norm_of_nonneg (energy_nonneg Ω hΩ n),
      Real.norm_of_nonneg (energy_nonneg _ hω n)]
    exact energy_upper _ _ B hi n
  · intro n
    rw [Real.norm_of_nonneg (energy_nonneg _ hω n),
      Real.norm_of_nonneg (energy_nonneg Ω hΩ n)]
    have h := mul_le_mul_of_nonneg_left (energy_lower _ _ a lo n) (inv_nonneg.mpr ha.le)
    simpa only [← mul_assoc,inv_mul_cancel₀ (ne_of_gt ha),one_mul] using h

theorem exact_amplitude_domain (l₀ : ℝ) (hl : 0 < l₀) (Ω : Mode → ℝ)
    (a B : ℝ) (ha : 0 < a)
    (lo : ∀ k, a*waveNumber l₀ k ≤ Ω k)
    (hi : ∀ k, Ω k ≤ B*waveNumber l₀ k) (ψ : Fock) :
    ψ ∈ (diagonalHamiltonian Ω).domain ↔
      Memℓp (fun n : Occupation => (energy (waveNumber l₀) n : ℂ)*ψ n) 2 := by
  rw [full_occupation_domain l₀ hl Ω a B ha lo hi]
  exact weighted_domain occupationBasis (energy (waveNumber l₀)) ψ

theorem actual_occupation_eigenvector (Ω : Mode → ℝ) (n : Occupation) :
    diagonalHamiltonian Ω ⟨occupationBasis n,mode_mem occupationBasis (energy Ω) n⟩ =
      (energy Ω n : ℂ) • occupationBasis n :=
  mode_eval occupationBasis (energy Ω) n

/-- Real vacuum is the occupation indexed by the zero finitely-supported
function, not a vector of finite frequency cutoff. -/
theorem actual_vacuum_zero (Ω : Mode → ℝ) :
    diagonalHamiltonian Ω
      ⟨occupationBasis (0:Occupation),mode_mem occupationBasis (energy Ω) 0⟩ = 0 := by
  rw [actual_occupation_eigenvector]
  simp [energy,Finsupp.sum]

#print axioms full_occupation_selfadjoint
#print axioms full_occupation_domain
#print axioms exact_amplitude_domain
#print axioms actual_occupation_eigenvector
#print axioms actual_vacuum_zero
end LQG.Kinematics.RepairHybridMSOccupation
