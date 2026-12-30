import LQG.SpinFoam.PrincipalGramAlgebra

/-! Consequences of faithful finite Gram analyses for actual block
principal compression and coherent overlap. An occupied principal
block is a hypothesis, not proved here for the macro geometry. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem sumF_pos_of_entry {n : Nat} (f : Fin n→K) (h : ∀ i,0≤f i)
    (i : Fin n) (hi : 0<f i) :
    0<sumF n f := by
  have hn:=sumF_nonneg n f h
  have hz : sumF n f≠0 := by
    intro e
    have e1: f i=0 := (sumF_eq_zero_iff n f h).mp e i
    grind
  grind

/-- Actual finite weighted Gram tests are positive and detect the
whole analysis kernel, even for arbitrarily small positive weights. -/
def weightedEnergy {m n : Nat} (A : Fin m→Fin n→K) (w : Fin m→K)
    (x : Fin n→K) : K :=
  sumF m (fun i=>w i * (analysis A x i)^2)

theorem weighted_energy_zero_iff {m n : Nat} (A : Fin m→Fin n→K) (w : Fin m→K)
    (hw : ∀i,0<w i) (x : Fin n→K) :
    weightedEnergy A w x=0 ↔ analysis A x=(fun _=>0) := by
  unfold weightedEnergy
  have hn:∀ i,0≤w i*(analysis A x i)^2 :=
    fun i=>OrderedRing.mul_nonneg (Preorder.le_of_lt (hw i)) (OrderedRing.sq_nonneg)
  constructor
  · intro hz
    have hh:∀ i,w i*(analysis A x i)^2=0 := (sumF_eq_zero_iff m _ hn).mp hz
    funext i
    have h1:=hh i
    have h2:=hw i
    grind
  · intro hz
    rw [hz]
    have e : (fun i=>w i*(0:K)^2)=(fun _=>0) := by funext i; grind only
    rw [e,sumF_zero]

theorem weighted_energy_strict {m n : Nat} (A : Fin m→Fin n→K) (hA : faithful A)
    (w : Fin m→K) (hw : ∀ i,0<w i) (x : Fin n→K) (hx : x≠(fun _=>0)) :
    0<weightedEnergy A w x := by
  have hn : 0≤weightedEnergy A w x :=
    sumF_nonneg m _ (fun i=>OrderedRing.mul_nonneg (Preorder.le_of_lt (hw i)) (OrderedRing.sq_nonneg))
  have he : weightedEnergy A w x≠0 :=
    fun h=>hx (hA x ((weighted_energy_zero_iff A w hw x).mp h))
  grind

theorem normSq_linear_combination {n : Nat} (x y : Fin n→K) (a b : K) :
    normSq (fun i=>a*x i+b*y i)=
      a^2*normSq x+2*a*b*dotF x y+b^2*normSq y := by
  unfold normSq dotF
  have e : (fun i=>(a*x i+b*y i)^2)=
      (fun i=>a^2*(x i)^2+2*a*b*(x i*y i)+b^2*(y i)^2) := by
    funext i
    grind only
  rw [e]
  simp only [sumF_add,sumF_mul_left]

theorem finite_cauchy {n : Nat} (x y : Fin n→K) :
    (dotF x y)^2≤normSq x*normSq y := by
  by_cases h : normSq y=0
  · have e : y=(fun _=>0) := (normSq_zero_iff y).mp h
    rw [e]
    have e1:dotF x (fun _=>0)=0 := by
      unfold dotF
      have q : (fun i=>x i*(0:K))=(fun _=>0) := by funext i; grind only
      rw [q,sumF_zero]
    have e2:normSq (n:=n) (fun _=>(0:K))=0 := (normSq_zero_iff _).mpr rfl
    rw [e1,e2]
    grind
  · have hp:0<normSq y := by
      have q:=normSq_nonneg y
      grind
    have p:=normSq_nonneg (fun i=>normSq y*x i+(-(dotF x y))*y i)
    rw [normSq_linear_combination] at p
    have e : (normSq y)^2*normSq x+2*normSq y*(-(dotF x y))*dotF x y+
        (-(dotF x y))^2*normSq y =
        normSq y*(normSq x*normSq y-(dotF x y)^2) := by grind only
    rw [e] at p
    by_cases q : (dotF x y)^2≤normSq x*normSq y
    · exact q
    · have hneg : normSq x*normSq y-(dotF x y)^2<0 := by grind
      have v:=OrderedRing.mul_lt_mul_of_pos_left hneg hp
      rw [Semiring.mul_zero] at v
      grind

/-- An actual supplied left inverse yields an explicit finite Gram
frame constant, rather than just an existential positivity claim. -/
theorem leftInverse_norm_bound {m n : Nat} (A : Fin m→Fin n→K) (B : Fin n→Fin m→K)
    (h : ∀ x,analysis B (analysis A x)=x) (x : Fin n→K) :
    normSq x≤(sumF n (fun i=>normSq (B i)))*normSq (analysis A x) := by
  calc
    normSq x=normSq (analysis B (analysis A x)) := congrArg normSq (h x).symm
    _≤sumF n (fun i=>normSq (B i)*normSq (analysis A x)) := by
      change sumF n (fun i=>(dotF (B i) (analysis A x))^2)≤_
      exact sumF_mono n _ _ (fun i=>finite_cauchy _ _)
    _=(sumF n (fun i=>normSq (B i)))*normSq (analysis A x) :=
      sumF_mul_right n _ _

theorem finite_gram_constant {m n : Nat} (A : Fin m→Fin n→K) (B : Fin n→Fin m→K)
    (h : ∀ x,analysis B (analysis A x)=x) (x : Fin n→K)
    (hx:x≠(fun _=>0)) :
    0<sumF n (fun i=>normSq (B i)) := by
  have hn:=sumF_nonneg n (fun i=>normSq (B i)) (fun i=>normSq_nonneg _)
  have hp:=normSq_pos x hx
  have hb:=leftInverse_norm_bound A B h x
  by_cases hc : 0<sumF n (fun i=>normSq (B i))
  · exact hc
  · have e : sumF n (fun i=>normSq (B i))=0 := by grind
    rw [e,Semiring.zero_mul] at hb
    grind

theorem finite_frame_lower {m n : Nat} (A : Fin m→Fin n→K) (B : Fin n→Fin m→K)
    (h : ∀ x,analysis B (analysis A x)=x)
    (hc : 0<sumF n (fun i=>normSq (B i))) (x : Fin n→K) :
    (sumF n (fun i=>normSq (B i)))⁻¹ * normSq x≤
      normSq (analysis A x) := by
  let c:=sumF n (fun i=>normSq (B i))
  have hc' : 0<c := hc
  have hi : 0<c⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hc'
  have hn : c≠0 := by grind
  have hh : c⁻¹*c=1 := Field.inv_mul_cancel hn
  have hh1:=OrderedRing.mul_le_mul_of_nonneg_left (leftInverse_norm_bound A B h x) (Preorder.le_of_lt hi)
  change c⁻¹*normSq x≤c⁻¹*(c*normSq (analysis A x)) at hh1
  have e : c⁻¹*(c*normSq (analysis A x))=normSq (analysis A x) := by grind only
  rw [e] at hh1
  exact hh1

/-- Columns are the actual components in one physical color block
of a finite basis of principal modes. Rows are physical frame tests. -/
def frameOverlap {p m n : Nat} (A : Fin m→Fin n→K) (xs : Fin p→Fin n→K) : K :=
  sumF p (fun j=>normSq (analysis A (xs j)))

def sampledOverlap {p m n : Nat} (A : Fin m→Fin n→K) (xs : Fin p→Fin n→K) : K :=
  sumF m (fun i=>sumF p (fun j=>(analysis A (xs j) i)^2))

theorem exact_overlap_exchange {p m n : Nat}
    (A : Fin m→Fin n→K) (xs : Fin p→Fin n→K) :
    frameOverlap A xs=sampledOverlap A xs := by
  unfold frameOverlap sampledOverlap normSq
  exact sumF_swap p m _

theorem occupied_block_overlap {p m n : Nat}
    (A : Fin m→Fin n→K) (hA : faithful A) (xs : Fin p→Fin n→K)
    (j : Fin p) (hj : xs j≠(fun _=>0)) :
    0<sampledOverlap A xs := by
  rw [← exact_overlap_exchange]
  unfold frameOverlap
  have h : 0<normSq (analysis A (xs j)) := by
    apply normSq_pos
    intro e
    exact hj (hA (xs j) e)
  exact sumF_pos_of_entry _ (fun i=>normSq_nonneg _) j h

theorem block_overlap_lower {p m n : Nat} (A : Fin m→Fin n→K)
    (xs : Fin p→Fin n→K) (c : K)
    (h : ∀ x,c*normSq x≤normSq (analysis A x)) :
    c*sumF p (fun j=>normSq (xs j))≤sampledOverlap A xs := by
  rw [← exact_overlap_exchange]
  unfold frameOverlap
  rw [←sumF_mul_left]
  exact sumF_mono p _ _ (fun i=>h (xs i))

/-- Partial sum lower survives any actual positive convergent block sum.
The analytic upper-limit/existence premise belongs to the full Hilbert
operator, while this is its algebraic strict-positivity consequence. -/
def prefixEnergy (e : Nat→K) : Nat→K
  | 0=>0
  | n+1=>prefixEnergy e n+e n

theorem prefix_nonneg (e : Nat→K) (h : ∀n,0≤e n) (n : Nat) :
    0≤prefixEnergy e n := by
  induction n with
  | zero => simp only [prefixEnergy]; grind
  | succ n ih =>
    have h1:=h n
    simp only [prefixEnergy]
    grind

theorem full_block_limit_positive (e : Nat→K) (h : ∀n,0≤e n)
    (L : K) (hL : ∀n,prefixEnergy e n≤L) (j : Nat) (hj : 0<e j) :
    0<L := by
  have h0:=prefix_nonneg e h j
  have h1:=hL (j+1)
  simp only [prefixEnergy] at h1
  grind

theorem principal_shift_quadratic (rho d delta M t s : K)
    (hb : 0<delta-t*M) :
    rho+t*d+2*t*M*s-(delta-t*M)*s^2 ≤
      rho+t*d+(t*M)^2/(delta-t*M) := by
  let b:=delta-t*M
  have hb' : 0<b := hb
  have bn : b≠0 := by grind
  have bi : 0<b⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hb'
  have q : b⁻¹*b=1 := Field.inv_mul_cancel bn
  have h := OrderedRing.mul_nonneg (Preorder.le_of_lt bi)
        (OrderedRing.sq_nonneg (a:=b*s-t*M))
  have e : b⁻¹*(b*s-t*M)^2 =
        b*s^2-2*t*M*s+(t*M)^2*b⁻¹ := by grind only
  rw [e] at h
  change rho+t*d+2*t*M*s-b*s^2≤rho+t*d+(t*M)^2/b
  rw [Field.div_eq_mul_inv]
  grind

/-- Variational upper/lower tests on the true positive principal
cluster imply a right difference-quotient bound, without assuming
a simple top eigenvector. The Hilbert spectral gap premise is separate. -/
theorem principal_shift_slope (rho d delta M t lam : K)
    (ht : 0<t) (hb : 0<delta-t*M)
    (hl : rho+t*d≤lam)
    (hu : ∃s:K,lam≤rho+t*d+2*t*M*s-(delta-t*M)*s^2) :
    d≤(lam-rho)/t ∧ (lam-rho)/t≤d+t*M^2/(delta-t*M) := by
  obtain ⟨s,hs⟩:=hu
  have H:=IsPreorder.le_trans _ _ _ hs (principal_shift_quadratic rho d delta M t s hb)
  have tn : t≠0 := by grind
  have ti : 0<t⁻¹ := Field.IsOrdered.inv_pos_iff.mpr ht
  have te : t*t⁻¹=1 := Field.mul_inv_cancel tn
  have a : t*d≤lam-rho := by grind
  have b : lam-rho≤t*d+(t*M)^2/(delta-t*M) := by grind
  have al:=OrderedRing.mul_le_mul_of_nonneg_right a (Preorder.le_of_lt ti)
  have bl:=OrderedRing.mul_le_mul_of_nonneg_right b (Preorder.le_of_lt ti)
  rw [Field.div_eq_mul_inv]
  rw [Field.div_eq_mul_inv] at bl
  rw [Field.div_eq_mul_inv]
  constructor <;> grind only

/-- Exact finite Kraus quadratic-form map with all genuine shared
indices and arbitrary input shape test. This is a positive-form result;
the actual physical summability/half-amplitude identity is separate. -/
def krausForm {k m n : Nat} (A : Fin k→Fin m→Fin n→K)
    (Q : (Fin m→K)→K) (x : Fin n→K) : K :=
  sumF k (fun i=>Q (analysis (A i) x))

theorem kraus_form_nonneg {k m n : Nat} (A : Fin k→Fin m→Fin n→K)
    (Q : (Fin m→K)→K) (hQ : ∀x,0≤Q x) (x : Fin n→K) :
    0≤krausForm A Q x :=
  sumF_nonneg k _ (fun i=>hQ _)

theorem kraus_form_kernel {k m n : Nat} (A : Fin k→Fin m→Fin n→K)
    (Q : (Fin m→K)→K) (hQ : ∀x,0≤Q x) (x : Fin n→K) :
    krausForm A Q x=0 ↔ ∀i,Q (analysis (A i) x)=0 :=
  sumF_eq_zero_iff k _ (fun i=>hQ _)

theorem perron_form_kernel_invariant {k n : Nat} (A : Fin k→Fin n→Fin n→K)
    (Q : (Fin n→K)→K) (hQ : ∀x,0≤Q x) (rho : K)
    (hPhi : ∀x,krausForm A Q x=rho*Q x) (x : Fin n→K) (hx : Q x=0) :
    ∀i,Q (analysis (A i) x)=0 := by
  apply (kraus_form_kernel A Q hQ x).mp
  rw [hPhi,hx,Semiring.mul_zero]

theorem kraus_form_kernel_of_strict {k m n : Nat} (A : Fin k→Fin m→Fin n→K)
    (Q : (Fin m→K)→K) (hQ : ∀x,Q x=0 ↔ x=(fun _=>0))
    (hpos : ∀x,0≤Q x) (x : Fin n→K) :
    krausForm A Q x=0 ↔ ∀i,analysis (A i) x=(fun _=>0) := by
  rw [kraus_form_kernel A Q hpos]
  constructor
  · intro h i
    exact (hQ _).mp (h i)
  · intro h i
    exact (hQ _).mpr (h i)

/-- Countably many actual Kraus squares can be bounded by a fixed
positive full-form value; a zero full-form forces every square zero.
No absolute sum over arbitrarily many exterior labels is assumed. -/
theorem countable_perron_kernel (q : Nat→K) (hq : ∀i,0≤q i)
    (L : K) (hL : ∀n,prefixEnergy q n≤L) (hzero : L=0) :
    ∀ i,q i=0 := by
  intro i
  by_cases h : q i=0
  · exact h
  · have hp:0<q i := by have a:=hq i; grind
    have v:=full_block_limit_positive q hq L hL i hp
    grind

#print axioms kraus_form_kernel
#print axioms perron_form_kernel_invariant
#print axioms countable_perron_kernel

#print axioms finite_cauchy
#print axioms finite_frame_lower
#print axioms occupied_block_overlap
#print axioms full_block_limit_positive
#print axioms principal_shift_slope
end LQG.SpinFoam.PrincipalGramAlgebra
