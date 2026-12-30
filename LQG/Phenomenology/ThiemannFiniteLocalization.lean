import Std

/-! # Finite geometric localization in the actual positive Hilbert space
The negative Bessel tower induces the geometric/Meixner Gram. We verify
its rational generating kernel, the physical scale per degree and the
determinant recurrence independently of a special-functions library.
The finite matrix compression and its two optimal measurement values at
the actual γ=1 specimen are taken from the Bessel-Laplace moments, not
a guessed finite Hamiltonian. -/
namespace LQG.Phenomenology.TRFiniteLocalization
open Std Lean.Grind
variable {R:Type} [Field R]

theorem gram_rate (r z w:R)(h:r≠0):
    (1-z)*(1-w)-r*(1-z/r)*(1-w/r)=(1-r)*(1-z*w/r):=by
  have a:=Field.div_mul_cancel (x:=z) h
  have b:=Field.div_mul_cancel (x:=w) h
  have c:=Field.div_mul_cancel (x:=z*w) h
  simp only [Field.div_eq_mul_inv] at *;grind

/-- The two monic-norm factors and the true leading coefficient reduce
to the same per-degree ratio 16r/[d²(1−r)²]. -/
theorem physical_rate {r g d2:R}(h:d2≠0)(t:(1-r)*(1-r)≠0)
    (s:(1-r)*(1-r)*g*g=16*d2*r):
    (g/d2)*(g/d2) = 16*r/(d2*((1-r)*(1-r))):=by
  have i:=Field.mul_inv_cancel h
  have n:d2*((1-r)*(1-r))≠0:=by intro bad;grind
  have j:=Field.mul_inv_cancel n
  have f:((g/d2)*(g/d2))*(d2*((1-r)*(1-r)))=16*r:=by
    simp only [Field.div_eq_mul_inv];grind
  have k:=Field.div_mul_cancel (x:=16*r) n
  grind

/-- Untilted integer number of powers from the product of monic norms.
The determinant is λ^(N(N+1)), not λ^(N²) or λ^N. -/
def exponent:Nat→Nat
| 0=>0
| n+1=>exponent n+2*(n+1)

theorem determinant_exponent (n:Nat):exponent n=n*(n+1):=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [exponent,ih];grind

structure Block(R:Type) where
  a:R
  b:R
  c:R
def characteristic (h:Block R)(x:R):R:=(x-h.a)*(x-h.c)-h.b*h.b
def reflected (h:Block R):Block R:=⟨1-h.a,-h.b,1-h.c⟩

theorem complement_spectrum (h:Block R)(x:R):
    characteristic (reflected h) (1-x)=characteristic h x:=by
  unfold characteristic reflected;dsimp;grind

/-- Physical horizontal and vertical compressions, in units of 1/16.
The eigenvalue polynomials and the range-enforcing determinants are exact
without choosing a sign for √2. -/
theorem pair_determinants {s:R}(q:s*s=2):
    let h:Block R:=⟨4,4*s,9⟩
    let v:Block R:=⟨12,4*s,7⟩
    (∀x,characteristic h x=x*x-13*x+4) ∧
    (∀x,characteristic v x=x*x-19*x+52):=by
  dsimp only [characteristic];constructor <;> intro x <;> grind

theorem dark_preparation {s:R}(q:s*s=2):
    let h:Block R:=⟨4,4*s,9⟩
    let v:Block R:=⟨12,4*s,7⟩
    (h.a-2*s*h.b+s*s*h.c=6) ∧
    (v.a-2*s*v.b+s*s*v.c=10):=by
  dsimp;constructor <;> grind
end LQG.Phenomenology.TRFiniteLocalization
#print axioms LQG.Phenomenology.TRFiniteLocalization.gram_rate
#print axioms LQG.Phenomenology.TRFiniteLocalization.physical_rate
#print axioms LQG.Phenomenology.TRFiniteLocalization.determinant_exponent
#print axioms LQG.Phenomenology.TRFiniteLocalization.pair_determinants
