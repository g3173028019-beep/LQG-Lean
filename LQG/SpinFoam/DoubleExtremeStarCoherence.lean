import LQG.SpinFoam.BinaryDephasingPrincipalProbe
import LQG.SpinFoam.PerronReducingCorner
import LQG.SpinFoam.ActualCornerResidualProbe

/-! Whole shape pair sewing for two actual theta cells and exact
departure from a physical color compression. The local Lorentz
operator bounds are analytical inputs, not treated as scalars or
independent shapes. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def matrixTranspose {m n : Nat} (A : Fin m→Fin n→K) : Fin n→Fin m→K :=
  fun i j=>A j i

theorem frob_transpose {m n : Nat} (A : Fin m→Fin n→K) :
    frobSq (matrixTranspose A)=frobSq A := by
  unfold frobSq normSq matrixTranspose
  exact sumF_swap n m _

theorem mmul_transpose {n : Nat} (A B : SqMatrix K n) :
    matrixTranspose (mmul A B)=mmul (matrixTranspose B) (matrixTranspose A) := by
  funext i j
  unfold matrixTranspose mmul
  apply congrArg (sumF n)
  funext k
  grind only

theorem frob_col_sum {m n : Nat} (A : Fin m→Fin n→K) :
    frobSq A=sumF n (fun j=>normSq (fun i=>A i j)) := by
  unfold frobSq normSq
  exact sumF_swap m n _

theorem mmul_col {n : Nat} (A B : SqMatrix K n) (j : Fin n) :
    (fun i=>mmul A B i j)=analysis A (fun i=>B i j) := by
  funext i
  rfl

/-- A true lower on every input tag direction gives a Frobenius
lower for an arbitrary matrix of output/side-tag coefficients. -/
theorem left_frob_floor {n : Nat} (A X : SqMatrix K n) (a : K)
    (hA:∀v,a*normSq v≤normSq (analysis A v)) :
    a*frobSq X≤frobSq (mmul A X) := by
  rw [frob_col_sum X,frob_col_sum (mmul A X),←sumF_mul_left]
  apply sumF_mono
  intro j
  rw [mmul_col]
  exact hA _

/-- The other side may be a transposed physical shape matrix;
taking the whole transpose keeps all entanglement and norms. -/
theorem right_frob_floor {n : Nat} (B X : SqMatrix K n) (b : K)
    (hB:∀v,b*normSq v≤normSq (analysis B v)) :
    b*frobSq X≤frobSq (mmul X (matrixTranspose B)) := by
  have h:=left_frob_floor B (matrixTranspose X) b hB
  have e : matrixTranspose (mmul X (matrixTranspose B)) =
      mmul B (matrixTranspose X) := by
    rw [mmul_transpose]
    rfl
  rw [←e,frob_transpose,frob_transpose] at h
  exact h

/-- Two genuine theta shape maps glued along a full normalized
identity may contain any unitary slot transport U. Their minimum
shape energies multiply; the whole paired vector retains the
full Frobenius size of that actual identity. -/
theorem sewn_theta_frob_floor {n : Nat} (A B U : SqMatrix K n) (a b : K)
    (ha:0≤a)
    (hA:∀v,a*normSq v≤normSq (analysis A v))
    (hB:∀v,b*normSq v≤normSq (analysis B v)) :
    a*b*frobSq U≤frobSq (mmul (mmul A U) (matrixTranspose B)) := by
  rw [mmul_assoc]
  have h1:=right_frob_floor B U b hB
  have h2:=left_frob_floor A (mmul U (matrixTranspose B)) a hA
  have h3:=OrderedRing.mul_le_mul_of_nonneg_left h1 ha
  have e:a*b*frobSq U=a*(b*frobSq U) := by grind only
  rw [e]
  exact IsPreorder.le_trans _ _ _ h3 h2

theorem identity_transport_frob {n : Nat} (U : SqMatrix K n)
    (hU : ∀j,normSq (fun i=>U i j)=1) : frobSq U=repeatScalar 1 n := by
  rw [frob_col_sum]
  have e:(fun j=>normSq (fun i=>U i j))=(fun _=>1) := funext hU
  rw [e,sumF_const_repeated]

/-- Complete two-tetra shape pairing earns the full actual dimension,
not a chosen single intertwiner or rank-one cup. -/
theorem sewn_theta_full_tag_floor {n : Nat} (A B U : SqMatrix K n) (a b : K)
    (ha:0≤a)
    (hA:∀v,a*normSq v≤normSq (analysis A v))
    (hB:∀v,b*normSq v≤normSq (analysis B v))
    (hU : ∀j,normSq (fun i=>U i j)=1) :
    a*b*repeatScalar 1 n≤frobSq (mmul (mmul A U) (matrixTranspose B)) := by
  rw [←identity_transport_frob U hU]
  exact sewn_theta_frob_floor A B U a b ha hA hB

/-- Strict local lower norms mean the true two-cell glued map
is faithful even with the complete slot permutation in the middle. -/
theorem theta_floor_faithful {n : Nat} (A : SqMatrix K n) (a : K)
    (ha:0<a) (hA:∀v,a*normSq v≤normSq (analysis A v)) : faithful A := by
  intro v h
  by_cases e:v=(fun _=>0)
  · exact e
  · have hn:=normSq_pos v e
    have h1:=OrderedRing.mul_pos ha hn
    have h2:=hA v
    rw [h,(normSq_zero_iff _).mpr rfl] at h2
    grind

/-- Exact physical kept versus removed intermediate-state norm
difference; either part may carry entanglement. -/
theorem complete_vs_compressed_two_step {n : Nat}
    (kept removed : Fin n→K) (h : dotF kept removed=0) :
    normSq (fun i=>kept i+removed i)-normSq kept=normSq removed := by
  have e:(fun i=>kept i+removed i)=(fun i=>1*kept i+1*removed i) := by
    funext i; grind only
  rw [e,normSq_linear_combination,h]
  grind only

theorem complete_vs_compressed_strict {n : Nat}
    (kept removed test : Fin n→K) (h : dotF kept removed=0)
    (ht:normSq test=1) (c : K) (hc:0≤c)
    (w:c≤dotF test removed) :
    c^2≤normSq (fun i=>kept i+removed i)-normSq kept := by
  rw [complete_vs_compressed_two_step kept removed h]
  have h1:=finite_cauchy test removed
  rw [ht,Semiring.one_mul] at h1
  have p:0≤dotF test removed := by grind
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right w hc
  have h3:=OrderedRing.mul_le_mul_of_nonneg_left w p
  grind only

/-- Two independent physical ranges of labels give a true double
sum of disjoint exterior weights, not an independence assertion
about their spectral eigenvectors. -/
theorem two_label_family_floor {m n : Nat} (w : Fin m→Fin n→K)
    (c : K) (h:∀i j,c≤w i j) :
    repeatScalar (repeatScalar c n) m≤sumF m (fun i=>sumF n (w i)) := by
  rw [←sumF_const_repeated]
  apply sumF_mono
  intro i
  rw [←sumF_const_repeated]
  exact sumF_mono n _ _ (h i)

#print axioms frob_transpose
#print axioms left_frob_floor
#print axioms right_frob_floor
#print axioms sewn_theta_full_tag_floor
#print axioms theta_floor_faithful
#print axioms complete_vs_compressed_strict
#print axioms two_label_family_floor
end LQG.SpinFoam.PrincipalGramAlgebra
