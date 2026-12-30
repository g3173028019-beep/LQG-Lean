import Lean

/- Finite four-half-spin contractions underlying a readout of the ordinary
   uncut Wilson band. No noncompact integral or reflection property is assumed. -/
namespace LQG.SpinFoam.WilsonOrientationReadout
open Lean.Grind

def bitAt (n i : Nat) : Nat := n / (2^i) % 2

/-- Components of the integer SU(2) singlet before its normalization. -/
def eps (a b : Nat) : Int :=
  if a=b then 0 else if a=0 then 1 else -1

def cap (n i j : Nat) : Int := eps (bitAt n i) (bitAt n j)

/-- Pairings 01|23, 02|31 and 03|12. Physical unit tensors have
    components one half of the integers below. -/
def a (n : Nat) : Int := cap n 0 1 * cap n 2 3
def b (n : Nat) : Int := cap n 0 2 * cap n 3 1
def c (n : Nat) : Int := cap n 0 3 * cap n 1 2

def dot (v w : Nat → Int) : Int :=
  ((List.range 16).map fun n => v n * w n).sum

theorem gram :
    dot a a=4 ∧ dot b b=4 ∧ dot c c=4 ∧
    dot a b= -2 ∧ dot b c= -2 ∧ dot c a= -2 := by decide

theorem schouten :
    (List.range 16).all (fun n => decide (a n+b n+c n=0))=true := by decide

/-- Tr[P_a P_b P_c]/dim on the actual two-dimensional singlet.
    Clearing the squared unnormalized norms and dim gives -1/16. -/
theorem normalizedThreeProbe :
    16 * (dot a b * dot b c * dot c a) =
      -(2*(dot a a * dot b b * dot c c)) := by decide

theorem normalizedTwoProbe :
    8 * (dot a b * dot b a) = 2*(dot a a * dot b b) := by decide

/-- Parity of sign changes around a tetra ring follows from telescoping. -/
def ringProduct {K : Type} [CommRing K] : List K → K → K → K
  | [], x, y => x*y
  | z::zs, x, y => (x*z)*ringProduct zs z y

theorem closedSigns {K : Type} [CommRing K] (zs : List K) (x y : K)
    (h : ∀ z ∈ zs, z*z=1) : ringProduct zs x y=x*y := by
  induction zs generalizing x y with
  | nil => rfl
  | cons z zs ih =>
    have hz : z*z=1 := h z (by simp)
    have ht : ∀ w ∈ zs, w*w=1 := by
      intro w hw
      exact h w (by simp [hw])
    simp only [ringProduct, ih z y ht]
    grind only

variable {K : Type} [CommRing K]

/-- Bloch-vector identity for three real rank-one qubit probes.
    b is the sum of their three pairwise scalar products. -/
theorem threeProbeFloorNumerator (b : K) :
    2*(1+b)+1=3+2*b := by grind only

#print axioms gram
#print axioms normalizedThreeProbe
#print axioms closedSigns
end LQG.SpinFoam.WilsonOrientationReadout
