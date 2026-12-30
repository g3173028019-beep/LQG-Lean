import LQG.SpinFoam.PrincipalSpectralFrame

/-! The full reflected transfer uses genuinely shared half-amplitude
Kraus indices, not separate internal radial summands. These finite
theorems prove the rank-one reciprocity reduction and the cross-Gram
bound for arbitrary coherent sums over the same genuine indices. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def transitionEnergy {k m n : Nat} (A : Fin k→Fin m→Fin n→K)
    (x : Fin n→K) (y : Fin m→K) : K :=
  sumF k (fun i=>(dotF y (analysis (A i) x))^2)

theorem transition_zero_iff {k m n : Nat} (A : Fin k→Fin m→Fin n→K)
    (x : Fin n→K) (y : Fin m→K) :
    transitionEnergy A x y=0 ↔ ∀ i,dotF y (analysis (A i) x)=0 := by
  unfold transitionEnergy
  rw [sumF_eq_zero_iff k _ (fun i=>OrderedRing.sq_nonneg)]
  constructor
  · intro h i
    have q:=h i
    grind
  · intro h i
    rw [h]
    grind only

/-- True HS self-adjointness yields reciprocity of rank-one tests.
Thus any forbidden forward support-to-complement transition forbids
every reverse complement-to-support Kraus coefficient individually. -/
theorem reciprocal_support_reduces {k l m n : Nat}
    (A : Fin k→Fin m→Fin n→K) (B : Fin l→Fin n→Fin m→K)
    (P : (Fin n→K)→Prop) (Qperp : (Fin m→K)→Prop)
    (hr : ∀x y,transitionEnergy A x y=transitionEnergy B y x)
    (hf : ∀x y,P x→Qperp y→∀i,dotF y (analysis (A i) x)=0) :
    ∀x y,P x→Qperp y→∀i,dotF x (analysis (B i) y)=0 := by
  intro x y hx hy
  apply (transition_zero_iff B y x).mp
  rw [←hr]
  exact (transition_zero_iff A x y).mpr (hf x y hx hy)

/-- Entrywise reversal follows from equality of the genuine total
nonnegative squared transition tests on countable Kraus data. -/
theorem countable_reciprocal_zero (a b : Nat→K)
    (ha : ∀i,0≤a i) (hb : ∀i,0≤b i) (L : K)
    (hB : ∀n,prefixEnergy b n≤L)
    (hA : ∀n,prefixEnergy a n=0)
    (hcomplete : (∀n,prefixEnergy a n≤0)→L≤0) :
    ∀i,b i=0 := by
  have h0:∀n,prefixEnergy a n≤0 := by intro n; rw [hA]; exact IsPreorder.le_refl _
  have hL:=hcomplete h0
  have hp:=hB 0
  simp only [prefixEnergy] at hp
  have e:L=0 := by grind
  exact countable_perron_kernel b hb L hB e

def colGram {m n : Nat} (A : Fin m→Fin n→K) (i j : Fin n) : K :=
  sumF m (fun u=>A u i*A u j)

def crossGram {m p n : Nat} (A : Fin m→Fin n→K) (B : Fin p→Fin n→K) :
    Fin m→Fin p→K := fun i j=>dotF (A i) (B j)

def frobSq {m n : Nat} (A : Fin m→Fin n→K) : K :=
  sumF m (fun i=>normSq (A i))

def frobInner {m n : Nat} (A B : Fin m→Fin n→K) : K :=
  sumF m (fun i=>dotF (A i) (B i))

theorem frob_nonneg {m n : Nat} (A : Fin m→Fin n→K) : 0≤frobSq A :=
  sumF_nonneg m _ (fun i=>normSq_nonneg _)

theorem gram_column_formula {m n : Nat} (A : Fin m→Fin n→K) (x : Fin n→K)
    (i : Fin n) : gramOp A x i=sumF n (fun j=>colGram A i j*x j) := by
  unfold gramOp adjoint analysis dotF colGram
  have h : sumF m (fun j=>A j i*sumF n (fun k=>A j k*x k)) =
      sumF m (fun j=>sumF n (fun k=>A j i*(A j k*x k))) := by
    apply congrArg (sumF m)
    funext j
    exact (sumF_mul_left n _ _).symm
  rw [h,sumF_swap]
  apply congrArg (sumF n)
  funext j
  rw [←sumF_mul_right]
  apply congrArg (sumF m)
  funext i'
  grind only

theorem gram_column_energy {m n : Nat} (A : Fin m→Fin n→K) (x : Fin n→K) :
    normSq (analysis A x)=sumF n (fun i=>sumF n (fun j=>x i*x j*colGram A i j)) := by
  rw [←gram_energy]
  unfold dotF
  apply congrArg (sumF n)
  funext i
  rw [gram_column_formula,←sumF_mul_left]
  apply congrArg (sumF n)
  funext j
  grind only

theorem cross_row_energy {m p n : Nat} (A : Fin m→Fin n→K) (B : Fin p→Fin n→K)
    (i : Fin m) : normSq (crossGram A B i)=normSq (analysis B (A i)) := by
  apply congrArg normSq
  funext j
  unfold crossGram analysis dotF
  apply congrArg (sumF n)
  funext k
  grind only

/-- Exact cross-Gram squared norm equals the inner product of the two
column Grams. This is the complete rectangular Kraus-coherent block
comparison, with no independent rank-one assumption on the Kraus maps. -/
theorem cross_gram_frob_identity {m p n : Nat}
    (A : Fin m→Fin n→K) (B : Fin p→Fin n→K) :
    frobSq (crossGram A B)=frobInner (colGram A) (colGram B) := by
  unfold frobSq frobInner dotF
  have h : (fun i=>normSq (crossGram A B i)) =
      (fun i=>sumF n (fun u=>sumF n (fun v=>A i u*A i v*colGram B u v))) := by
    funext i
    rw [cross_row_energy,gram_column_energy]
  rw [h,sumF_swap]
  apply congrArg (sumF n)
  funext u
  rw [sumF_swap]
  apply congrArg (sumF n)
  funext v
  unfold colGram
  rw [sumF_mul_right]

theorem row_gram_frob_identity {m n : Nat} (A : Fin m→Fin n→K) :
    frobSq (crossGram A A)=frobSq (colGram A) := by
  rw [cross_gram_frob_identity]
  unfold frobInner frobSq
  apply congrArg (sumF n)
  funext i
  exact dot_self _

theorem frob_linear_combination {m n : Nat} (A B : Fin m→Fin n→K) (a b : K) :
    frobSq (fun i j=>a*A i j+b*B i j)=
       a^2*frobSq A+2*a*b*frobInner A B+b^2*frobSq B := by
  unfold frobSq frobInner
  have h : (fun i=>normSq (fun j=>a*A i j+b*B i j)) =
      (fun i=>a^2*normSq (A i)+2*a*b*dotF (A i) (B i)+b^2*normSq (B i)) := by
    funext i
    exact normSq_linear_combination _ _ a b
  rw [h,sumF_add,sumF_add,sumF_mul_left,sumF_mul_left,sumF_mul_left]

theorem frob_zero_iff {m n : Nat} (A : Fin m→Fin n→K) :
    frobSq A=0 ↔ A=(fun _ _=>0) := by
  unfold frobSq
  rw [sumF_eq_zero_iff m _ (fun i=>normSq_nonneg _)]
  constructor
  · intro h
    funext i
    exact (normSq_zero_iff _).mp (h i)
  · intro h i
    rw [h]
    exact (normSq_zero_iff _).mpr rfl

theorem frob_cauchy {m n : Nat} (A B : Fin m→Fin n→K) :
    (frobInner A B)^2≤frobSq A*frobSq B := by
  by_cases h : frobSq B=0
  · have e: B=(fun _ _=>0) := (frob_zero_iff _).mp h
    have he : frobInner A B=0 := by
      unfold frobInner dotF
      rw [e]
      have h1 : (fun i=>sumF n (fun j=>A i j*(0:K)))=(fun _=>0) := by
        funext i
        have h2 : (fun j=>A i j*(0:K))=(fun _=>0) := by funext j; grind only
        rw [h2,sumF_zero]
      rw [h1,sumF_zero]
    rw [he,h]
    grind
  · have hp:0<frobSq B := by have h1:=frob_nonneg B; grind
    have v:=frob_nonneg (fun i j=>frobSq B*A i j+(-(frobInner A B))*B i j)
    rw [frob_linear_combination] at v
    have e : (frobSq B)^2*frobSq A+2*frobSq B*(-(frobInner A B))*frobInner A B+
        (-(frobInner A B))^2*frobSq B =
          frobSq B*(frobSq A*frobSq B-(frobInner A B)^2) := by grind only
    rw [e] at v
    by_cases q : (frobInner A B)^2≤frobSq A*frobSq B
    · exact q
    · have hn:frobSq A*frobSq B-(frobInner A B)^2<0 := by grind
      have p:=OrderedRing.mul_lt_mul_of_pos_left hn hp
      rw [Semiring.mul_zero] at p
      grind

/-- Squared HS Cauchy for cross corners of a jointly positive Gram:
for the same family of genuine half amplitudes, cross propagation
cannot exceed the geometric mean of the diagonal propagated norms. -/
theorem cross_corner_bound {m p n : Nat}
    (A : Fin m→Fin n→K) (B : Fin p→Fin n→K) :
    (frobSq (crossGram A B))^2≤
        frobSq (crossGram A A)*frobSq (crossGram B B) := by
  rw [cross_gram_frob_identity,row_gram_frob_identity,row_gram_frob_identity]
  exact frob_cauchy _ _

/-- The two diagonal restriction pressure bounds imply a squared
cross norm estimate at arbitrary finite rank. Square roots and the
infinite HS completion are handled in the physical companion. -/
theorem strict_cross_pressure {m p n : Nat}
    (A : Fin m→Fin n→K) (B : Fin p→Fin n→K) (u v : K)
    (hu : frobSq (crossGram A A)≤u) (hv : frobSq (crossGram B B)≤v) :
    (frobSq (crossGram A B))^2≤u*v := by
  have h0:=frob_nonneg (crossGram A A)
  have h1:=frob_nonneg (crossGram B B)
  have hu0:0≤u := by grind
  have e:=OrderedRing.mul_le_mul_of_nonneg_right hu h1
  have f:=OrderedRing.mul_le_mul_of_nonneg_left hv hu0
  exact IsPreorder.le_trans _ _ _ (cross_corner_bound A B) (IsPreorder.le_trans _ _ _ e f)

/-- A unique top direction invariant up to its normalized phase and a
genuine rephasing covariance force the given cross matrix element out.
The scalar phase mismatch is an actual sufficient mechanism, NOT
deduced for EPRL solely from side-admissibility. -/
theorem phase_forbidden_corner (a phase : K) (h : phase≠1)
    (he : phase*a=a) : a=0 := by
  have hz:(phase-1)*a=0 := by grind only
  have hn:phase-1≠0 := by grind only
  have hi:(phase-1)⁻¹*(phase-1)=1 := Field.inv_mul_cancel hn
  calc
    a=(phase-1)⁻¹*((phase-1)*a) := by grind only
    _=0 := by rw [hz]; grind only

#print axioms reciprocal_support_reduces
#print axioms countable_reciprocal_zero
#print axioms cross_gram_frob_identity
#print axioms frob_cauchy
#print axioms cross_corner_bound
#print axioms strict_cross_pressure
#print axioms phase_forbidden_corner
end LQG.SpinFoam.PrincipalGramAlgebra
