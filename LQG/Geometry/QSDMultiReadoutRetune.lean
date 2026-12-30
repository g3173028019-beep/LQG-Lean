import LQG.Geometry.QSDKleinJointRetuning

namespace LQG.Geometry.QSDMultiReadoutRetune
open LQG.Geometry.QSDKleinJointRetuning
-- In the paired (01)|(23) unequal-spin class the two scalar exterior
-- blocks are equal within each color pair.  The remaining scalar defect
-- weighs exactly the sum of the k=2,3 orientation coefficients.
def scalarPairWeight (i j : Nat) : Int := eps i j 2 + eps i j 3

def pairWeights : M := ids.map (fun i => ids.map (scalarPairWeight i))
theorem actual_pair_weights : pairWeights =
 [[0,0,-1,1],[0,0,1,-1],[1,-1,0,0],[-1,1,0,0]] ∨
 pairWeights = [[0,0,1,-1],[0,0,-1,1],[-1,1,0,0],[1,-1,0,0]] := by
 decide +kernel

theorem paired_scalar_slot (i j : Nat) (hi : i < 4) (hj : j < 4)
    (s0 s1 : Int) :
    eps i j 0 * s0 + eps i j 1 * s0 + eps i j 2 * s1 + eps i j 3 * s1
      = scalarPairWeight i j * (s1 - s0) := by
  have hs : eps i j 0 + eps i j 1 + eps i j 2 + eps i j 3 = 0 := by
    have h : ∀ i j : Fin 4, eps i.val j.val 0 + eps i.val j.val 1 +
        eps i.val j.val 2 + eps i.val j.val 3 = 0 := by decide +kernel
    exact h ⟨i,hi⟩ ⟨j,hj⟩
  unfold scalarPairWeight
  grind

-- If the common scalar-defect map has rank bounded by the source
-- dimension, a six-readout regular band loses at most that dimension.
-- The Hilbert-space factorization and rank bound are analytic.
theorem six_readout_survival (m r lost : Nat) (hl : lost ≤ m)
    (hr : m ≤ 2*r) : 4*r ≤ 6*r-lost := by omega

theorem six_readout_near_full (m r lost d : Nat) (hl : lost ≤ m)
    (hd : m ≤ r+d) : 5*m ≤ 6*r-lost + 6*d := by omega

-- With two normalized exterior densities and the same defect coefficient
-- map, annihilating that coefficient cancels both defects exactly.
theorem common_defect_free {S Y Z C : Type}
    (e d : Y → S) (l : Z → Y) (r : Z → C)
    (s t : C → S) (zeroC : C) (zeroS : S) (add : S → S → S)
    (hadd : ∀ x, add x zeroS = x) (hs : s zeroC = zeroS) (ht : t zeroC = zeroS)
    (b bp : Z → S)
    (hb : ∀ z, b z = add (e (l z)) (s (r z)))
    (hbp : ∀ z, bp z = add (d (l z)) (t (r z)))
    (z : Z) (hz : r z = zeroC) :
    e (l z) = b z ∧ d (l z) = bp z := by
  constructor
  · rw [hb, hz, hs, hadd]
  · rw [hbp, hz, ht, hadd]

#print axioms actual_pair_weights
#print axioms paired_scalar_slot
#print axioms six_readout_survival
#print axioms six_readout_near_full
#print axioms common_defect_free
end LQG.Geometry.QSDMultiReadoutRetune
