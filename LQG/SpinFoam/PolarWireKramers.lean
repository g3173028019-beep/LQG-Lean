import Lean

/- Exact doubled-complex magnetic pairs with real coefficient algebra.
   A direct sum of these blocks is the m,-m pairing of a half-integral
   spin carrier. Nothing asserts that generic complex LS tensors are real. -/
namespace LQG.SpinFoam.PolarWireKramers
open Lean.Grind

structure Pair (R : Type) where
  a : R
  b : R
  c : R
  d : R

variable {R : Type} [CommRing R]
def trv (v : Pair R) : Pair R := ⟨-v.c, v.d, v.a, -v.b⟩
def minus (v : Pair R) : Pair R := ⟨-v.a,-v.b,-v.c,-v.d⟩
def reIP (v w : Pair R) : R := v.a*w.a+v.b*w.b+v.c*w.c+v.d*w.d
def imIP (v w : Pair R) : R := v.a*w.b-v.b*w.a+v.c*w.d-v.d*w.c

theorem squareMinus (v : Pair R) : trv (trv v) = minus v := by
  cases v
  simp [trv, minus]

theorem orthogonalPartner (v : Pair R) :
    reIP v (trv v) = 0 ∧ imIP v (trv v) = 0 := by
  cases v
  simp [trv, reIP, imIP] <;> grind only

theorem equalDiagonal (v : Pair R) : reIP (trv v) (trv v) = reIP v v := by
  cases v
  simp [trv, reIP] <;> grind only

/-- Cartan factors t_m=x+i y and t_-m=x-i y. -/
def cartan (x y : R) (v : Pair R) : Pair R :=
  ⟨x*v.a-y*v.b,x*v.b+y*v.a,x*v.c+y*v.d,x*v.d-y*v.c⟩

theorem cartanCovariance (x y : R) (v : Pair R) :
    trv (cartan x y v)=cartan x y (trv v) := by
  cases v
  unfold trv cartan
  congr 1 <;> grind only

/-- Once a real-weight wire intertwines time reversal, the
    polarized qubit's two output columns have exactly scalar Gram. -/
theorem poleCodeGram (H : Pair R → Pair R) (h : ∀ v, H (trv v)=trv (H v))
    (v : Pair R) :
    reIP (H v) (H (trv v))=0 ∧ imIP (H v) (H (trv v))=0 ∧
    reIP (H (trv v)) (H (trv v))=reIP (H v) (H v) := by
  rw [h]
  exact ⟨(orthogonalPartner _).1,(orthogonalPartner _).2,equalDiagonal _⟩

#print axioms cartanCovariance
#print axioms poleCodeGram
end LQG.SpinFoam.PolarWireKramers
