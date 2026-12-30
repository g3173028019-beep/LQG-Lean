import LQG.SpinFoam.InteriorLowAllTagPressure

/- Exact endpoint all-tag pair-rank stack for the physical low
geodesic tensor. No extra side multiplicity is inserted. -/
namespace LQG.SpinFoam.EndpointLowAllTagPressure
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
open LQG.SpinFoam.GrowingMatchedEquatorReturn LQG.SpinFoam.InteriorLowAllTagPressure

def gap (a b c d : Nat) : Nat := max (max (a-b) (b-a)) (max (c-d) (d-c))

/-- Doubled-spin pair admissibility forces the minimal
possible intermediate dimension to grow with either pair gap. -/
theorem pair_gap_dim (a b c d s : Nat)
    (h1:a≤b+s) (h2:b≤a+s) (h3:c≤d+s) (h4:d≤c+s) :
    gap a b c d+1≤s+1 := by
  unfold gap
  omega

set_option maxHeartbeats 1200000 in
theorem actual_endpoint_colour_edges :
    (unmatched.filter (fun e=>allFaces.any
        (fun t=>containsEdge e t && (nIn t==0 || nIn t==3)))).length=4 := by decide +kernel

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Distinct coupled pair ranks go into orthogonal output blocks.
The stacked row across the whole side-tag basis therefore costs
only the maximal squared singlet weight, not the rank count. -/
theorem rank_stack_bound {m n : Nat} (w : Fin m→K)
    (v : Fin m→Fin n→K) (mu : K)
    (h : ∀ i,(w i)^2≤mu) :
    sumF m (fun i=>(w i)^2*normSq (v i))≤
       mu*sumF m (fun i=>normSq (v i)) := by
  rw [← sumF_mul_left]
  apply sumF_mono
  intro i
  exact OrderedRing.mul_le_mul_of_nonneg_right (h i) (normSq_nonneg (v i))

#print axioms pair_gap_dim
#print axioms actual_endpoint_colour_edges
#print axioms rank_stack_bound
end LQG.SpinFoam.EndpointLowAllTagPressure
