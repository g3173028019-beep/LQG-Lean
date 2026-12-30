import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

/-! # Microscopic spinor Poisson brackets for the two-node, two-leg candy graph
Entries z and their formal conjugates are independent Wirtinger coordinates, specialized
later on the physical real slice. Four two-component spinors produce eight complex
Darboux pairs. The physical bracket is −i times the algebraic bracket W below.
We differentiate the explicit bilinears/determinants using Mathlib's polynomial
derivation; commutation of channels and the nonzero brackets are *outputs*.
Assanioussi–Livine, https://arxiv.org/pdf/2601.21644v2 , §II.C. -/
namespace LQG.Canonical.Candy.Spinor
open MvPolynomial
noncomputable section

abbrev P := MvPolynomial ℕ ℂ

/-- Indices 0…7 are physical complex oscillator coordinates. Polynomial atom 2j is
z_j and 2j+1 its barred mate. Each node uses two 2-spinors at addresses n…n+3. -/
def z (j : ℕ) : P := X (2*j)
def zb (j : ℕ) : P := X (2*j+1)
def wterm (j : ℕ) (p q : P) : P :=
  pderiv (2*j) p * pderiv (2*j+1) q - pderiv (2*j+1) p * pderiv (2*j) q

def W (p q : P) : P :=
  wterm 0 p q + wterm 1 p q + wterm 2 p q + wterm 3 p q +
  wterm 4 p q + wterm 5 p q + wterm 6 p q + wterm 7 p q

def bracket (p q : P) : P := C (-Complex.I) * W p q

def localE (n : ℕ) : P := zb n * z (n+2) + zb (n+1) * z (n+3)
def localEb (n : ℕ) : P := z n * zb (n+2) + z (n+1) * zb (n+3)
def localF (n : ℕ) : P := z n * z (n+3) - z (n+1) * z (n+2)
def localFb (n : ℕ) : P := zb n * zb (n+3) - zb (n+1) * zb (n+2)
def nrm (n : ℕ) : P := zb n*z n + zb (n+1)*z (n+1)

def E : P := localE 0 * localE 4
def Eb : P := localEb 0 * localEb 4
def F : P := localF 0 * localF 4
def Fb : P := localFb 0 * localFb 4

/-- To avoid denominators at the graph phase-space layer these are 2A and 2a. -/
def total2 : P := nrm 0 + nrm 2
def diff2 : P := nrm 0 - nrm 2

local macro "spin_norm" : tactic =>
  `(tactic| (norm_num [W, wterm, total2, diff2, E, Eb, F, Fb, localE, localEb, localF, localFb,
     nrm, z, zb, pderiv_mul, pderiv_X, Pi.single_apply] <;> ring))

/-- These are identities in the polynomial before imposing closure or norm matching. -/
theorem channels_EF : W E F = 0 := by spin_norm
theorem channels_EFb : W E Fb = 0 := by spin_norm
theorem channels_EbF : W Eb F = 0 := by spin_norm
theorem channels_EbFb : W Eb Fb = 0 := by spin_norm

theorem total_weights : W total2 E = 0 ∧ W total2 Eb = 0 ∧
    W total2 F = -2*F ∧ W total2 Fb = 2*Fb := by
  refine ⟨?_,?_,?_,?_⟩ <;> spin_norm

theorem diff_weights : W diff2 E = 2*E ∧ W diff2 Eb = -2*Eb ∧
    W diff2 F = 0 ∧ W diff2 Fb = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> spin_norm

theorem E_self_bracket : W E Eb =
    (nrm 0 - nrm 2)*(localE 4*localEb 4) + (nrm 4 - nrm 6)*(localE 0*localEb 0) := by
  spin_norm

theorem F_self_bracket : W F Fb =
    (nrm 0 + nrm 2)*(localF 4*localFb 4) + (nrm 4 + nrm 6)*(localF 0*localFb 0) := by
  spin_norm

/-- Local Lagrange identity links the two channels before taking endpoint products. -/
theorem spinor_gram (n : ℕ) : localE n*localEb n + localF n*localFb n = nrm n * nrm (n+2) := by
  simp only [localE, localEb, localF, localFb, nrm, Nat.add_assoc, Nat.reduceAdd]
  ring

#print axioms channels_EF
#print axioms total_weights
#print axioms E_self_bracket
#print axioms F_self_bracket
end
end LQG.Canonical.Candy.Spinor
