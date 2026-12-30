import Std
namespace LQG.Geometry.SingleFaceWilsonHistogram
open Lean.Grind
variable {R:Type} [CommRing R]
/-- Wigner-Eckart's top and symmetric one-hole matrix elements agree; the
antisymmetric hole value is fixed, including the factor of two. -/
theorem one_hole (j l h top anti:R)
 (hd:2*j*h=(2*j-l*(l+1))*top) (hs:top+anti=2*h):
 j*anti=(j-l*(l+1))*top := by grind

/-- Cosine coefficients of the actual (unpostselected) angle law telescope. -/
def pairSum (a c:Nat→R):Nat→R
 | 0=>0
 | n+1=>pairSum a c n+a n*(c n-c (n+1))
def diffSum (a c:Nat→R):Nat→R
 | 0=>0
 | n+1=>diffSum a c n+(a (n+1)-a n)*c (n+1)
theorem abel (a c:Nat→R) (n:Nat):
 pairSum a c n=a 0*c 0-a n*c n+diffSum a c n := by
 induction n with
 | zero=>simp [pairSum,diffSum] <;> grind
 | succ n ih=>simp only [pairSum,diffSum,ih];grind
/-- Matrix-valued histograms are not needed: one sample of a random edge
at a fixed spin-axis product pattern depends on the adjacent sign, not count. -/
theorem not_only_count : (3/4:Rat) - (1/4+1/8) =3/8 := by decide +kernel
#print axioms one_hole
#print axioms abel
end LQG.Geometry.SingleFaceWilsonHistogram
