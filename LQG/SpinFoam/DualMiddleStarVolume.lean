import LQG.SpinFoam.UniformCrossingStarSpectrum
import LQG.SpinFoam.DoubleExtremeStarCoherence

/-! Quantitative concentration in low pair-coupling versus regular
area-shape directions. Native finite inequalities, together with
the actual joint crossing symbol and SU2 geometric arguments in
the companion. No entire transfer's volume distribution is assumed. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def tailMass {n : Nat} (w : Fin n→K) (large : Fin n→Bool) : K :=
  sumF n (fun i=>if large i then w i else 0)

/-- Tight pair-coupling distribution implies vanishing rescaled
second moment when the true angular-momentum window is bounded
above on the physical normalized scale. -/
theorem bounded_moment_from_tail {n : Nat} (w val : Fin n→K)
    (large : Fin n→Bool) (e M : K)
    (hw:∀i,0≤w i) (hn:sumF n w=1) (he:0≤e)
    (hsmall:∀i,large i=false→val i≤e)
    (hlarge:∀i,large i=true→val i≤M) :
    sumF n (fun i=>w i*val i) ≤ e+M*tailMass w large := by
  unfold tailMass
  have h : sumF n (fun i=>w i*val i)≤
      sumF n (fun i=>e*w i+M*(if large i then w i else 0)) := by
    apply sumF_mono
    intro i
    cases hbit:large i
    · simp only [hbit,Bool.false_eq_true,ite_false,Semiring.mul_zero]
      have a:=OrderedRing.mul_le_mul_of_nonneg_left (hsmall i hbit) (hw i)
      grind only
    · simp only [hbit,ite_true]
      have a:=OrderedRing.mul_le_mul_of_nonneg_left (hlarge i hbit) (hw i)
      have b:=OrderedRing.mul_nonneg he (hw i)
      grind
  rw [sumF_add,sumF_mul_left,sumF_mul_left,hn,Semiring.mul_one] at h
  exact h

/-- Orthogonal shape-field approximation controls probability in
the complementary pair-coupling subspace. Low has support only in
the chosen finite multipole range. -/
theorem tail_norm_from_low_approx {n : Nat} (x low : Fin n→K)
    (large : Fin n→Bool) (hlow:∀i,large i=true→low i=0) :
    sumF n (fun i=>if large i then (x i)^2 else 0)≤
       normSq (fun i=>x i-low i) := by
  unfold normSq
  apply sumF_mono
  intro i
  cases h:large i
  · simp only [h,Bool.false_eq_true,ite_false]
    exact OrderedRing.sq_nonneg
  · simp only [h,ite_true,hlow i h]
    grind

/-- Total probability in a large-volume spectral tail is bounded
by its nonnegative squared moment divided by the actual threshold
squared. The cleared form does not presume a continuum spectrum. -/
theorem squared_tail_markov {n : Nat} (w q : Fin n→K)
    (large : Fin n→Bool) (eps : K)
    (hw:∀i,0≤w i) (h:∀i,large i=true→eps^2≤(q i)^2) :
    eps^2*tailMass w large≤sumF n (fun i=>w i*(q i)^2) := by
  unfold tailMass
  rw [←sumF_mul_left]
  apply sumF_mono
  intro i
  cases he:large i
  · simp only [he,Bool.false_eq_true,ite_false,Semiring.mul_zero]
    exact OrderedRing.mul_nonneg (hw i) OrderedRing.sq_nonneg
  · simp only [he,ite_true]
    have e:=OrderedRing.mul_le_mul_of_nonneg_right (h i he) (hw i)
    grind only

/-- Finite overlap split for an actual shared pair-spin projector.
Given a low-volume crossing direction and an ordinary nondegenerate
LS direction, the two orthogonal spectral tails control their
overlap. No asymptotic exact coefficients are needed by this step. -/
theorem complementary_overlap_bound {n : Nat}
    (xLow xHigh yLow yHigh : Fin n→K)
    (h1:dotF xLow yHigh=0) (h2:dotF xHigh yLow=0)
    (hx:normSq xLow≤1) (hy:normSq yHigh≤1) :
    (dotF (fun i=>xLow i+xHigh i) (fun i=>yLow i+yHigh i))^2
        ≤2*(normSq yLow+normSq xHigh) := by
  have hA:=finite_cauchy xLow yLow
  have hB:=finite_cauchy xHigh yHigh
  have hA':(dotF xLow yLow)^2≤normSq yLow := by
    have e:=OrderedRing.mul_le_mul_of_nonneg_right hx (normSq_nonneg yLow)
    rw [Semiring.one_mul] at e
    exact IsPreorder.le_trans _ _ _ hA e
  have hB':(dotF xHigh yHigh)^2≤normSq xHigh := by
    have e:=OrderedRing.mul_le_mul_of_nonneg_left hy (normSq_nonneg xHigh)
    rw [Semiring.mul_one] at e
    exact IsPreorder.le_trans _ _ _ hB e
  have h : dotF (fun i=>xLow i+xHigh i) (fun i=>yLow i+yHigh i)=
      dotF xLow yLow+dotF xHigh yHigh := by
    unfold dotF at *
    have e : (fun i=>(xLow i+xHigh i)*(yLow i+yHigh i)) =
       (fun i=>xLow i*yLow i+xLow i*yHigh i+xHigh i*yLow i+xHigh i*yHigh i) := by
      funext i; grind only
    rw [e,sumF_add,sumF_add,sumF_add,h1,h2]
    grind only
  rw [h]
  have he:=OrderedRing.sq_nonneg (a:=dotF xLow yLow-dotF xHigh yHigh)
  grind only

/-- If the whole emitted positive matrix dominates one genuine
rank-one column v, then the same positive dominance survives
the spectral shape projection. This algebraic theorem is applied
after the complete Kraus sum, never to separately signed terms. -/
theorem projected_rank_one_shape_floor {n : Nat}
    (A : (Fin n→K)→K) (P : Fin n→Fin n→K) (v x : Fin n→K)
    (hA:∀u,(dotF v u)^2≤A u) :
    (dotF (adjoint P v) x)^2≤A (analysis P x) := by
  have h:=adjoint_pair P x v
  have h1:dotF (adjoint P v) x=dotF v (analysis P x) := by
    unfold dotF at *
    have a:(fun i=>adjoint P v i*x i)=(fun i=>x i*adjoint P v i) := by funext i; grind only
    have b:(fun i=>v i*analysis P x i)=(fun i=>analysis P x i*v i) := by funext i; grind only
    rw [a,b,h]
  rw [h1]
  exact hA _

/-- Full positive weight of mutually orthogonal macro-area outcomes
can be bounded simultaneously, without presuming independent
intermediate history measurements. -/
theorem family_low_volume_weight {m n : Nat}
    (w : Fin m→Fin n→K) (c : K)
    (h:∀i j,c≤w i j) :
    repeatScalar (repeatScalar c n) m≤sumF m (fun i=>sumF n (w i)) :=
  two_label_family_floor w c h

#print axioms bounded_moment_from_tail
#print axioms tail_norm_from_low_approx
#print axioms squared_tail_markov
#print axioms complementary_overlap_bound
#print axioms projected_rank_one_shape_floor
#print axioms family_low_volume_weight
end LQG.SpinFoam.PrincipalGramAlgebra
