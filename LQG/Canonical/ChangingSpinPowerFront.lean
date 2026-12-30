import Std
/-! Finite-time sharp propagation on the untruncated changing-spin history
tree. The newest sign is the first list entry. Rows include both children,
the parent and an arbitrary diagonal, so this is not the creation-only
operator. No cancellation between different walks can affect the first
arrival at a specific history. The minimum scalar laws explicitly include
complex amplitudes; no positivity, stochastic normalization or path-count
interpretation is required. -/
namespace LQG.Canonical.HistoryPower
abbrev Word := List Bool

section Rows
variable {K : Type} [OfNat K 0] [OfNat K 1] [Mul K] [Add K]
def incoming (a : Word → Bool → K) (f : Word → K) : Word → K
  | [] => 0
  | b::p => a p b * f p
def row (d : Word → K) (a : Word → Bool → K) (f : Word → K) (p : Word) : K :=
  d p * f p + (a p true * f (true::p) + a p false * f (false::p)) + incoming a f p
def wave (d : Word → K) (a : Word → Bool → K) : Nat → Word → K
  | 0, [] => 1
  | 0, _::_ => 0
  | n+1, p => row d a (wave d a n) p
def geodesic (a : Word → Bool → K) : Word → K
  | [] => 1
  | b::p => a p b * geodesic a p

variable (d : Word → K) (a : Word → Bool → K)
  (mulZero : ∀ x : K, x * 0 = 0) (zeroAdd : ∀ x : K, 0 + x = x)
include mulZero zeroAdd
theorem outside (n : Nat) (p : Word) (h : n < p.length) : wave d a n p = 0 := by
  induction n generalizing p with
  | zero => cases p with
    | nil => simp at h
    | cons => rfl
  | succ n ih =>
    cases p with
    | nil => simp at h
    | cons b p =>
      have hp : n < p.length := by simpa using h
      simp only [wave, row, incoming, ih p hp,
        ih (b::p) (by simp; omega), ih (true::b::p) (by simp; omega),
        ih (false::b::p) (by simp; omega), mulZero, zeroAdd]
theorem first_arrival (p : Word) : wave d a p.length p = geodesic a p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [List.length_cons, wave, row, incoming]
    rw [outside d a mulZero zeroAdd p.length (b::p) (by simp),
      outside d a mulZero zeroAdd p.length (true::b::p) (by simp; omega),
      outside d a mulZero zeroAdd p.length (false::b::p) (by simp; omega)]
    simp only [mulZero,zeroAdd,ih,geodesic]
/-- In any ball cut of depth M, deleting all outgoing rows of words on its
boundary leaves the root's amplitudes through time M unchanged. The
finite section comparison does not require the boundary degree to be
replaced by a reflecting/fictitious edge. -/
def dirichletWave (d : Word → K) (a : Word → Bool → K) (M : Nat) : Nat → Word → K
  | 0, [] => 1
  | 0, _::_ => 0
  | n+1,p => if p.length ≤ M then row d a (dirichletWave d a M n) p else 0

theorem finite_exact (M n : Nat) (hn : n ≤ M) :
    ∀p, dirichletWave d a M n p = wave d a n p := by
  induction n with
  | zero => intro p; cases p <;> rfl
  | succ n ih =>
    intro p
    have e : dirichletWave d a M n = wave d a n := funext (ih (by omega))
    simp only [dirichletWave,e]
    split
    · rfl
    · rename_i h; exact (outside d a mulZero zeroAdd (n+1) p (by omega)).symm
end Rows
#print axioms outside
#print axioms first_arrival
#print axioms finite_exact
end LQG.Canonical.HistoryPower
