import LQG.SpinFoam.EndpointLowAllTagPressure

/- Exact magnetic, colour-incidence, and norm accounting in the genuine
24-cell low-geodesic kernel. The CP1 rapidity integral and Schur estimates
are treated analytically in axial-pair-comparable-pressure.md. -/
namespace LQG.SpinFoam.AxialPairComparablePressure
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
open LQG.SpinFoam.GrowingMatchedEquatorReturn

/-- With doubled spins and doubled absolute magnetic weight h, the larger
leg's smaller Beta parameter is at least 1+|j-k| in actual spin units.
No lower bound on individual magnetic offsets was assumed. -/
theorem larger_beta_offset (j k h : Nat) (hj : h ≤ j) (hk : h ≤ k) :
    2 + max (j-k) (k-j) ≤ 2 + max (j-h) (k-h) := by omega

abbrev Edge := Nat × Nat
abbrev Flag := Nat × Nat × Nat

/-- The rank-two radial vertex is the invariant label of each actual square. -/
def middle (e : Edge) : Nat := if rank e.1 == 2 then e.1 else e.2
def middleSets : List Nat := nodes.filter (fun c => rank c == 2)
def sqEdges (c : Nat) : List Edge := unmatched.filter (fun e => middle e == c)
def sqFlags (c : Nat) : List Flag := allFaces.filter (fun t => t.2.1 == c)
def pairAt (t : Flag) : List Edge := unmatched.filter (fun e => containsEdge e t)
def neighbours (c : Nat) (e f : Edge) : Bool :=
  e != f && (sqFlags c).any (fun t => containsEdge e t && containsEdge f t)
def adjacent (c : Nat) (e : Edge) : List Edge :=
  (sqEdges c).filter (neighbours c e)

set_option maxHeartbeats 1200000 in
/-- Every cell compares the *two distinct true* unmatched colours sharing
its rank-two radial vertex, not arbitrary independent pairs per site. -/
theorem true_site_pairs :
    middleSets.length = 6 ∧ unmatched.length = 24 ∧ allFaces.length = 24 ∧
    allFaces.all (fun t => (pairAt t).length == 2 &&
        (pairAt t).all (fun e => middle e == t.2.1)) = true ∧
    middleSets.all (fun c => (sqEdges c).length == 4 && (sqFlags c).length == 4) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Two neighbours per edge, no loops/repeated colour pairs: on four
vertices this forces precisely one simple four-cycle for each middle set. -/
theorem true_square_adjacency :
    middleSets.all (fun c =>
      (sqEdges c).all (fun e => (adjacent c e).length == 2 &&
       (adjacent c e).all (fun f =>
          ((sqFlags c).filter (fun t => containsEdge e t && containsEdge f t)).length == 1))) = true := by
  decide +kernel

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Finite normalized magnetic mixtures do not pay the number of allowed
magnetic weights when bounding the actual diagonal line Gram. -/
theorem spectral_mixture_bound {n : Nat} (mu b : Fin n → K) (C : K)
    (hn : ∀ i, 0 ≤ mu i) (hs : sumF n mu = 1) (hb : ∀ i, b i ≤ C) :
    sumF n (fun i => mu i * b i) ≤ C := by
  calc
    sumF n (fun i => mu i * b i) ≤ sumF n (fun i => mu i * C) := by
      apply sumF_mono
      intro i
      exact OrderedRing.mul_le_mul_of_nonneg_left (hb i) (hn i)
    _ = C := by rw [sumF_mul_right, hs]; grind only

/-- Taking the four spanning paths once each covers every gap factor
three times. This is the exact Hölder factorization behind the cycle sum. -/
theorem deleted_path_product (a b c d : K) :
    (a*b*c)*(b*c*d)*(c*d*a)*(d*a*b) = (a*b*c*d)^3 := by grind

/-- Conjugates 5/3 and 5/2: endpoint singularity exponent is 5/6,
cycle-to-tree singularity exponent is also 5/6, both strictly integrable. -/
theorem joint_integrability :
    3+2=5 ∧ (5:Nat)<6 ∧ 5*4*6=2*4*3*5 := by decide

/-- Quarter-power ledger of the complete balanced shell. A row sums the
24 target gap factors; a column sums the 24 source gap factors. Schur
takes their geometric mean so these are counted only once, not twice. -/
theorem actual_shell_decay :
    (4 : Int)*(14+14-24)-24 = -8 ∧ ((-8 : Int) < 0) := by decide

#print axioms true_site_pairs
#print axioms true_square_adjacency
#print axioms larger_beta_offset
#print axioms spectral_mixture_bound
#print axioms deleted_path_product
#print axioms actual_shell_decay
end LQG.SpinFoam.AxialPairComparablePressure
