/- Selected integer-color source/special-loop sector of original QSD,
   published Master and ALM dust. Finite graph-color separation and
   layer invariance; antiunitary extension and physical domain in note. -/
namespace LQG.Geometry.QSDMasterALMInvariantIntegerSector

/-- Spins are doubled. Fundamental new arcs have label 1; a chosen
    original admissible ALM spin-two loop has label 4. -/
def NoFundamental (es : List Nat) : Prop := ∀ j ∈ es, j ≠ 1

theorem integerAppendPreserves (es : List Nat) (h : NoFundamental es) :
    NoFundamental (4 :: es) := by
  intro j hj
  simp only [List.mem_cons] at hj
  rcases hj with rfl | hj
  · decide
  · exact h j hj

theorem deletionPreserves (j : Nat) (es : List Nat) (h : NoFundamental (j :: es)) :
    NoFundamental es := by
  intro a ha
  exact h a (List.mem_cons_of_mem j ha)

theorem fundamentalOutputExcluded (es : List Nat) :
    ¬ NoFundamental (1 :: es) := by
  intro h
  exact h 1 (List.mem_cons_self) rfl

theorem doubleFundamentalOutputExcluded (es : List Nat) :
    ¬ NoFundamental (1 :: 1 :: es) := fundamentalOutputExcluded (1 :: es)

open Lean.Grind
variable {R : Type} [CommRing R]

/-- Real holonomy coefficient times two magnetic generators:
    conjugation flips both J factors, hence preserves the word. -/
theorem evenMagneticConjugation (h J K : R) :
 h*(-J)*(-K)=h*J*K := by grind

/-- Signed volume cubic flips, while its squared absolute argument
    and hence the real spectral positive-volume function do not. -/
theorem oddCubicAbs (a b c : R) :
 ((-a)*(-b)*(-c))*((-a)*(-b)*(-c))=(a*b*c)*(a*b*c) := by grind

#print axioms integerAppendPreserves
#print axioms deletionPreserves
#print axioms fundamentalOutputExcluded
#print axioms doubleFundamentalOutputExcluded
#print axioms evenMagneticConjugation
#print axioms oddCubicAbs
end LQG.Geometry.QSDMasterALMInvariantIntegerSector
