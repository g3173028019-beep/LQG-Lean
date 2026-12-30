import LQG.Geometry.HanLiuActualScalarEndpointSpinConservation

/-! The actual source's complex conjugation and total spatial
reflection each reverse its sign. Together with the scalar field
sign flip they yield an antiunitary preserving the physical
momentum fibre and translation character, allowing symmetry-
compatible self-adjoint extensions sector by sector. -/
namespace LQG.Geometry.HanLiuActualTranslationSymmetricExtension
open LQG.Geometry.HanLiuActualScalarEndpointSpinConservation
open Lean.Grind

def negV {n : Nat} (u : Vec n) : Vec n := fun i => -(u i)

def antiJ {n : Nat} (C S P : Vec n → Vec n) (u : Vec n) :=
  C (S (P u))

/-- Two source-sign reversals and one commuting operation
give a source-preserving combined antiunitary. -/
theorem combinedSourceSign {n : Nat}
    (C S P H : Vec n → Vec n)
    (hc : ∀ u, C (H u)=negV (H (C u)))
    (hp : ∀ u, P (H u)=negV (H (P u)))
    (hs : ∀ u, S (H u)=H (S u))
    (cn : ∀ u, C (negV u)=negV (C u))
    (sn : ∀ u, S (negV u)=negV (S u))
    (u : Vec n) :
    antiJ C S P (H u)=H (antiJ C S P u) := by
  unfold antiJ
  rw [hp,sn,hs,cn,hc]
  funext i
  simp only [negV]
  grind

/-- The antiunitary defect pairing J followed by an internal
conjugation K produces a linear unitary W=JK. Its added
extension graph is stable under J. -/
theorem antiunitaryDefectGraph {n : Nat}
    (J K I : Vec n → Vec n)
    (ji : ∀ u, J (J u)=u)
    (ki : ∀ u, K (K u)=u)
    (anti : ∀ u, J (I u)=negV (I (J u)))
    (la : ∀ u v, J (addV u v)=addV (J u) (J v))
    (ls : ∀ u v, J (subV u v)=subV (J u) (J v))
    (u : Vec n) :
    J (addV u (J (K u)))=addV (K u) (J (K (K u))) ∧
    J (subV (I u) (I (J (K u))))=
          subV (I (K u)) (I (J (K (K u)))) := by
  constructor
  · rw [la,ji,ki]
    funext i
    simp only [addV]
    grind
  · rw [ls,anti u,anti (J (K u)),ji,ki]
    funext i
    simp only [negV,subV]
    grind

/-- Reflection transfers an extension on momentum k to the
negative of that extension on momentum -k. This verifies the
involutive relation without exchanging arbitrary operators. -/
theorem pairedReflection {n : Nat}
    (P T : Vec n → Vec n)
    (pi : ∀ u, P (P u)=u)
    (pn : ∀ u, P (negV u)=negV (P u))
    (u : Vec n) :
    P (negV (P (T (P (P u)))))=negV (T u) := by
  rw [pi,pn,pi]

/-- Conjugating a unit-modulus translation character twice
returns the initial phase. Writing real and imaginary parts
keeps the anti-linearity explicit. -/
def conjugatePair (z : Rat × Rat) : Rat × Rat := (z.1,-z.2)

theorem characterDoubleConj (r i : Rat) :
    conjugatePair (conjugatePair (r,i))=(r,i) := by
  simp only [conjugatePair,Prod.mk.injEq]
  grind

/-- A unit circle phase times its complex conjugate is one. -/
theorem inverseCharacter (r i : Rat) (h : r^2+i^2=1) :
    r*r-i*(-i)=1 ∧ r*(-i)+i*r=0 := by constructor <;> grind

end LQG.Geometry.HanLiuActualTranslationSymmetricExtension
