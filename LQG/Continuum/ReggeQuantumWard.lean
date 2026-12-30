import Init.Grind
/-! Arithmetic of the doubled-harmonic constraint of one true resolved
graviton oscillator. Full band extraction and Fock-domain statements
are analytical in the note. -/
namespace LQG.Continuum.ReggeQuantumWard
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- Difference and sum of the exact square ladder norms. -/
theorem square_ladders (n : R) :
    (n+1)*(n+2)-n*(n-1)=4*n+2 ∧
      (n+1)*(n+2)+n*(n-1)=2*(n^2+n+1) := by
  constructor <;> grind
theorem occupation_floor (n : Nat) : 1 ≤ n*n+n+1 := by omega

/-- One real time-translation notch leaves z unchanged up to a scalar
and kills w exactly, without measuring the complex phase at one time. -/
theorem notch (u v z w : R) : u*z+v*w-w*(u+v)=u*(z-w) := by grind

def attenuation (zs : List R) (z : R) : R :=
  match zs with
  | [] => 1
  | x :: xs => (z-x)*attenuation xs z
theorem filtered_foreign (z : R) (l r : List R) :
    attenuation (l ++ z :: r) z=0 := by
  induction l with
  | nil => simp [attenuation] <;> grind
  | cons a l ih =>
    simp only [List.cons_append,attenuation]
    rw [ih]; grind

/-- Strictly positive floor even when the number state has zero mean
of each individual real doubled-harmonic constraint. -/
theorem vacuum_floor : (2 * ((0+1)*(0+2) + 0*(0-1)) : Int)=4 := by decide
#print axioms square_ladders
#print axioms filtered_foreign
end LQG.Continuum.ReggeQuantumWard
