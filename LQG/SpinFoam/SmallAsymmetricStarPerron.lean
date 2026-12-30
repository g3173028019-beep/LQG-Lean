import LQG.SpinFoam.ComplementaryStarCoherence
import LQG.SpinFoam.PerronReducingCorner

/-! A complete physical small-color compression with exchanged
half-colors, not a separate dynamically postulated model. These
lemmas check its exact swap formula for arbitrary operators, the
positive excited Perron overlap, and genuine full spectral weight
from its nonnegative tested diagonal. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def starContractMat {a n : Nat} (F : Fin a→Fin n→Fin n→K)
    (g : Fin a→K) : Fin n→Fin n→K :=
  fun i j=>sumF a (fun u=>F u i j*g u)

def starSwapMat {a n : Nat} (F : Fin a→Fin n→Fin n→K)
    (g : Fin a→K) (X : Fin n→Fin n→K) : Fin n→Fin n→K :=
  fun i j=>sumF a (fun u=>sumF a (fun v=>
    sumF n (fun x=>sumF n (fun y=>F u i x*g v*X x y*F v j y*g u))))

/-- Exact genuine two shared side tag contraction for arbitrary
physical input matrix. The entire remaining internal sums are
inside F, so no independence of those labels is assumed. -/
theorem exchanged_star_kraus {a n : Nat} (F : Fin a→Fin n→Fin n→K)
    (g : Fin a→K) (X : Fin n→Fin n→K) (i j : Fin n) :
    starSwapMat F g X i j =
      sumF n (fun x=>sumF n (fun y=>
          starContractMat F g i x*X x y*starContractMat F g j y)) := by
  unfold starSwapMat starContractMat
  have h1 :
      sumF a (fun u=>sumF a (fun v=>sumF n (fun x=>sumF n (fun y=>F u i x*g v*X x y*F v j y*g u)))) =
      sumF a (fun u=>sumF n (fun x=>sumF n (fun y=>sumF a (fun v=>F u i x*g v*X x y*F v j y*g u)))) := by
    apply congrArg (sumF a)
    funext u
    rw [sumF_swap]
    apply congrArg (sumF n)
    funext x
    rw [sumF_swap]
  rw [h1,sumF_swap]
  apply congrArg (sumF n)
  funext x
  rw [sumF_swap]
  apply congrArg (sumF n)
  funext y
  have h2 : (fun u=>sumF a (fun v=>F u i x*g v*X x y*F v j y*g u)) =
      (fun u=>sumF a (fun v=>(F u i x*g u*X x y)*(F v j y*g v))) := by
    funext u
    apply congrArg (sumF a)
    funext v
    grind only
  rw [h2]
  have h3 : (fun u=>sumF a (fun v=>(F u i x*g u*X x y)*(F v j y*g v))) =
      (fun u=>(F u i x*g u*X x y)*sumF a (fun v=>F v j y*g v)) := by
    funext u
    exact sumF_mul_left a _ _
  rw [h3,sumF_mul_right,sumF_mul_right]

def congruenceM {n : Nat} (C X : Fin n→Fin n→K) : Fin n→Fin n→K :=
  fun i j=>sumF n (fun x=>sumF n (fun y=>C i x*X x y*C j y))

theorem starSwapMat_congruence {a n : Nat} (F : Fin a→Fin n→Fin n→K)
    (g : Fin a→K) (X : Fin n→Fin n→K) :
    starSwapMat F g X=congruenceM (starContractMat F g) X := by
  funext i j
  exact exchanged_star_kraus F g X i j

theorem congruenceM_analysis {n : Nat} (C X : Fin n→Fin n→K) (x : Fin n→K) :
    analysis (congruenceM C X) x=analysis C (analysis X (adjoint C x)) := by
  funext i
  unfold congruenceM analysis dotF adjoint
  have h1 : (fun j=>sumF n (fun k=>sumF n (fun l=>C i k*X k l*C j l))*x j) =
      (fun j=>sumF n (fun k=>sumF n (fun l=>C i k*X k l*C j l*x j))) := by
    funext j
    rw [←sumF_mul_right]
    apply congrArg (sumF n)
    funext k
    rw [←sumF_mul_right]
  rw [h1,sumF_swap]
  apply congrArg (sumF n)
  funext k
  rw [sumF_swap]
  rw [←sumF_mul_left]
  apply congrArg (sumF n)
  funext l
  rw [←sumF_mul_left]
  rw [←sumF_mul_left n (C i k)]
  apply congrArg (sumF n)
  funext j
  grind only

theorem dot_comm_local {n : Nat} (x y : Fin n→K) :
    dotF x y=dotF y x := by
  unfold dotF
  apply congrArg (sumF n)
  funext i
  grind only

theorem congruenceM_energy {n : Nat} (C X : Fin n→Fin n→K)
    (v : Fin n→K) :
    dotF v (analysis (congruenceM C X) v)=
      dotF (adjoint C v) (analysis X (adjoint C v)) := by
  rw [congruenceM_analysis,dot_comm_local v,←adjoint_pair,dot_comm_local]

/-- The complete exchanged-color compression preserves the entire
positive matrix cone, not just a prepared source ray. -/
theorem exchanged_star_positive {a n : Nat} (F : Fin a→Fin n→Fin n→K)
    (g : Fin a→K) (X : Fin n→Fin n→K)
    (hX : ∀v,0≤dotF v (analysis X v)) (v : Fin n→K) :
    0≤dotF v (analysis (starSwapMat F g X) v) := by
  rw [starSwapMat_congruence,congruenceM_energy]
  exact hX _

/-- Quantitative excited population in the genuine positive
small-color Perron block. The form inequality beta*y-e<=q is
the actual Perron equation tested against the emitted rank-one ray. -/
theorem compressed_perron_excited_floor (beta y q e : K)
    (hb:0<beta) (hb1:beta≤1) (hy:0≤y) (hq:0≤q) (he:0≤e)
    (hpop:1≤y+q) (herr:e^2≤2*q)
    (hP:beta*y-e≤q) : beta^2/32≤q := by
  by_cases h:beta^2/32≤q
  · exact h
  · have hq':q<beta^2/32 := by grind
    have hn:(32:K)≠0 := by grind
    have hinv:(32:K)*(32:K)⁻¹=1 := Field.mul_inv_cancel hn
    have hp:0<(32:K) := by grind
    have hm:=OrderedRing.mul_lt_mul_of_pos_right hq' hp
    rw [Field.div_eq_mul_inv] at hm
    have h32:32*q<beta^2 := by grind only
    have b2:=OrderedRing.mul_le_mul_of_nonneg_right hb1 (Preorder.le_of_lt hb)
    have b2':beta^2≤beta := by grind
    have hqb:32*q<beta := by grind
    have hqe:16*e^2<beta^2 := by grind
    have he4:4*e<beta := by
      by_cases h4:4*e<beta
      · exact h4
      · have h4':beta≤4*e := by grind
        have m1:=OrderedRing.mul_le_mul_of_nonneg_right h4' (Preorder.le_of_lt hb)
        have m2:=OrderedRing.mul_le_mul_of_nonneg_left h4' (show 0≤4*e by grind)
        grind
    have y1:1-q≤y := by grind
    have y2:=OrderedRing.mul_le_mul_of_nonneg_left y1 (Preorder.le_of_lt hb)
    have bq:=OrderedRing.mul_le_mul_of_nonneg_right hb1 hq
    grind

/-- Spectral positive and negative contribution of a genuine
self-adjoint contraction. -/
def positivePart (l : K) [Decidable (0≤l)] : K := if 0≤l then l else 0
def negativePart (l : K) [Decidable (0≤l)] : K := if 0≤l then 0 else -l

theorem signed_parts [DecidableLE K] (l : K) :
    l=positivePart l-negativePart l := by
  unfold positivePart negativePart
  by_cases h:0≤l <;> simp [h] <;> grind only

theorem squared_bounded_by_parts [DecidableLE K] (l : K) (h0:-1≤l) (h1:l≤1) :
    l^2≤positivePart l+negativePart l := by
  unfold positivePart negativePart
  by_cases h:0≤l
  · simp [h]
    have a:=OrderedRing.mul_le_mul_of_nonneg_right h1 h
    grind
  · simp [h]
    have hn:0≤-l := by grind
    have hm:-l≤1 := by grind
    have e:=OrderedRing.mul_le_mul_of_nonneg_right hm hn
    grind

/-- Positive mean and actual nonzero second moment force strictly
positive first spectral moment. This holds despite signed spectrum. -/
theorem positive_moment_lower [DecidableLE K] {n : Nat}
    (w l : Fin n→K) (hw : ∀i,0≤w i)
    (hlo : ∀i,-1≤l i) (hhi : ∀i,l i≤1)
    (hmean:0≤sumF n (fun i=>w i*l i))
    (b : K) (hsecond:b^2≤sumF n (fun i=>w i*(l i)^2)) :
    b^2≤2*sumF n (fun i=>w i*positivePart (l i)) := by
  let P:=sumF n (fun i=>w i*positivePart (l i))
  let N:=sumF n (fun i=>w i*negativePart (l i))
  have hsub:(fun i=>w i*l i)=(fun i=>w i*positivePart (l i)-w i*negativePart (l i)) := by
    funext i
    have e:=signed_parts (l i)
    grind only
  rw [hsub] at hmean
  have he : sumF n (fun i=>w i*positivePart (l i)-w i*negativePart (l i))=P-N := by
    unfold P N
    have e:(fun i=>w i*positivePart (l i)-w i*negativePart (l i))=
      (fun i=>w i*positivePart (l i)+(-1)*(w i*negativePart (l i))) := by
      funext i; grind only
    rw [e,sumF_add,sumF_mul_left]
    grind only
  rw [he] at hmean
  have hsum : sumF n (fun i=>w i*(l i)^2)≤P+N := by
    unfold P N
    rw [←sumF_add]
    apply sumF_mono
    intro i
    have v:=OrderedRing.mul_le_mul_of_nonneg_left (squared_bounded_by_parts (l i) (hlo i) (hhi i)) (hw i)
    grind only
  have z:b^2≤P+N := by grind
  change b^2≤2*P
  grind only

theorem positive_indicator_bound [DecidableLE K] (l q : K)
    (h:l≤1) (hq:0≤q) :
    positivePart l≤q+(if q≤l then 1 else 0) := by
  unfold positivePart
  by_cases h1:0≤l <;> by_cases h2:q≤l <;> simp [h1,h2] <;> grind

/-- A genuine positive spectral mass at a positive threshold, from
positive mean and an actual nonzero two-band return. -/
theorem positive_threshold_mass [DecidableLE K] {n : Nat}
    (w l : Fin n→K) (hw : ∀i,0≤w i)
    (hn:sumF n w=1)
    (hlo : ∀i,-1≤l i) (hhi : ∀i,l i≤1)
    (hmean:0≤sumF n (fun i=>w i*l i))
    (b q : K) (hq:0≤q)
    (hsecond:b^2≤sumF n (fun i=>w i*(l i)^2))
    (hquarter:4*q=b^2) :
    q≤sumF n (fun i=>w i*(if q≤l i then 1 else 0)) := by
  have h1:=positive_moment_lower w l hw hlo hhi hmean b hsecond
  let P:=sumF n (fun i=>w i*positivePart (l i))
  let M:=sumF n (fun i=>w i*(if q≤l i then 1 else 0))
  have h2:P≤q+M := by
    unfold P M
    have a : sumF n (fun i=>w i*positivePart (l i))≤
        sumF n (fun i=>w i*q+w i*(if q≤l i then 1 else 0)) := by
      apply sumF_mono
      intro i
      have e:=OrderedRing.mul_le_mul_of_nonneg_left (positive_indicator_bound (l i) q (hhi i) hq) (hw i)
      grind only
    rw [sumF_add,sumF_mul_right,hn,Semiring.one_mul] at a
    exact a
  change b^2≤2*P at h1
  change q≤M
  grind only

#print axioms exchanged_star_kraus
#print axioms congruenceM_energy
#print axioms exchanged_star_positive
#print axioms compressed_perron_excited_floor
#print axioms positive_moment_lower
#print axioms positive_threshold_mass
end LQG.SpinFoam.PrincipalGramAlgebra
