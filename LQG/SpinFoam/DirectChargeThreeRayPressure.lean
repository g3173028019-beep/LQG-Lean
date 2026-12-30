import LQG.SpinFoam.NondegenerateThetaShapeRoute
import LQG.SpinFoam.ArbitraryExtremeFiniteMatching

/- Kernel facts for opening the fixed-normal direct matched wedge.
   Complete noncompact carrier analysis is in the companion note. -/
namespace LQG.SpinFoam.DirectChargeThreeRayPressure
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
open LQG.SpinFoam.GrowingMatchedEquatorReturn

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Realified finite Hilbert--Schmidt Bessel after the actual varying
direct colour, output multiplicity and matched multiplicity are all
opened together. w represents the squared norm of the weighted block. -/
theorem direct_weighted_bessel {m n : Nat} (F : Fin m → Fin n → K)
    (hf : ∀ i j, dotF (F i) (F j)=if i=j then 1 else 0)
    (v : Fin n → K) (w : Fin m → K) (A : K)
    (hA : 0≤A) (hw : ∀ i, w i≤A) :
    sumF m (fun i => w i*((analysis F v) i)^2) ≤ A*normSq v := by
  calc
    _ ≤ sumF m (fun i => A*((analysis F v) i)^2) := by
      apply sumF_mono
      intro i
      exact OrderedRing.mul_le_mul_of_nonneg_right (hw i)
        (OrderedRing.sq_nonneg (a:=(analysis F v) i))
    _ = A*normSq (analysis F v) := sumF_mul_left _ _ _
    _ ≤ A*normSq v := OrderedRing.mul_le_mul_of_nonneg_left
      (orthonormal_rows_bessel F hf v) hA

/-- In the common Cartan frame choose each endpoint e_i with the sign
of its actual magnetic m_i. The small fourth spin gives the K residual.
No bound from just one selected coupling rank is being assumed. -/
theorem physical_three_deficits (e f g m n p a b c k : Int)
    (hm : -k≤m+n+p ∧ m+n+p≤k)
    (h₁ : -a≤e-m ∧ e-m≤a) (h₂ : -b≤f-n ∧ f-n≤b)
    (h₃ : -c≤g-p ∧ g-p≤c) :
    -(a+b+c+k)≤e+f+g ∧ e+f+g≤a+b+c+k := by omega

set_option maxHeartbeats 1200000 in
theorem each_ordinary_twice :
    allFaces.length=24 ∧ unmatched.length=24 ∧ matched.length=12 ∧
    unmatched.all (fun e => (allFaces.filter (containsEdge e)).length==2)=true ∧
    matched.all (fun e => (allFaces.filter (containsEdge e)).length==2)=true := by
  decide +kernel

/-- Two equal half-edge fourth roots restore the true square-root
matched weight. Twenty-four cells at power -2 and twenty-four ordinary
colour moments at 1/4 instead of 1/2 give two actual radial powers. -/
theorem compact_dense_ledger :
    (24*2:Nat)=48 ∧ 14*2=28 ∧ 24*3=4*(12+6) ∧
    48-(28+12+6)=2 ∧ 2*3=6 := by decide

/-- The loss from two flag occurrences of a depressed matched colour
is three halves its log deficit, not an independently paid charge
multiplicity. Four-thirds of a radial log exactly consumes the margin. -/
theorem price_of_matched_deficit (r d : Int) (hr : 0≤4*r-3*d) :
    0≤2*(2*r)-3*d := by omega

#print axioms direct_weighted_bessel
#print axioms physical_three_deficits
#print axioms each_ordinary_twice
#print axioms compact_dense_ledger
#print axioms price_of_matched_deficit
end LQG.SpinFoam.DirectChargeThreeRayPressure
