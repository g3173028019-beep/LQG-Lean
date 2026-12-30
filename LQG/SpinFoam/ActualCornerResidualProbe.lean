import LQG.SpinFoam.CoherentOrbitFrame

/-! A posteriori source-free corner tests and a positive random-depth
spectral filter. The actual spin budget and integrated operator error
are separate certified analytic inputs, never presumed from this code. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def lazyWeight (l : K) : K := (1+l)/2

theorem lazy_nonneg (l : K) (h : -1≤l) : 0≤lazyWeight l := by
  unfold lazyWeight
  have a:0≤1+l := by grind
  have b:0<(2:K) := by grind
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg a (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr b))

theorem lazy_le_one (l : K) (h : l≤1) : lazyWeight l≤1 := by
  unfold lazyWeight
  have a:1+l≤2 := by grind
  have b:0<(2:K) := by grind
  have c:0<(2:K)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr b
  have d:(2:K)≠0 := by grind
  have e:(2:K)*(2:K)⁻¹=1 := Field.mul_inv_cancel d
  have f:=OrderedRing.mul_le_mul_of_nonneg_right a (Preorder.le_of_lt c)
  rw [Field.div_eq_mul_inv]
  grind only

theorem lazy_monotone (l m : K) (h : l≤m) : lazyWeight l≤lazyWeight m := by
  unfold lazyWeight
  have a:1+l≤1+m := by grind
  have b:0<(2:K) := by grind
  have f:=OrderedRing.mul_le_mul_of_nonneg_right a
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr b))
  simpa only [Field.div_eq_mul_inv] using f

theorem lambda_square_le_one (l : K) (h0:-1≤l) (h1:l≤1) : l^2≤1 := by
  have a:0≤1-l := by grind
  have b:0≤1+l := by grind
  have c:=OrderedRing.mul_nonneg a b
  grind

theorem square_power_bound (l : K) (h0:-1≤l) (h1:l≤1) (n : Nat) :
    (l^n)^2≤1 := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ n ih =>
    have he:l^(n+1)=l^n*l := by rw [Semiring.pow_succ]
    rw [he]
    have e:(l^n*l)^2=(l^n)^2*l^2 := by grind only
    rw [e]
    have q:=OrderedRing.mul_le_mul_of_nonneg_right ih (OrderedRing.sq_nonneg (a:=l))
    have h:=lambda_square_le_one l h0 h1
    rw [Semiring.one_mul] at q
    exact IsPreorder.le_trans _ _ _ q h

theorem nonnegative_power_monotone (a b : K) (ha:0≤a) (h:a≤b) (n : Nat) :
    a^n≤b^n := by
  have hb:0≤b := by grind
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact IsPreorder.le_refl _
  | succ n ih =>
    simp only [Semiring.pow_succ]
    have h1:=OrderedRing.mul_le_mul_of_nonneg_right ih ha
    have h2:=OrderedRing.mul_le_mul_of_nonneg_left h (radius_power_nonneg b hb n)
    exact IsPreorder.le_trans _ _ _ h1 h2

def dampedLazy (l : K) (p k : Nat) : K := (l^p)^2*(lazyWeight l)^k

/-- Actual adjacent depths may be replaced by a positive binomial
average of ordinary unmeasured depths, with even trace-class prefix. -/
theorem damped_lazy_nonneg (l : K) (h:-1≤l) (p k : Nat) :
    0≤dampedLazy l p k :=
  OrderedRing.mul_nonneg OrderedRing.sq_nonneg
    (radius_power_nonneg _ (lazy_nonneg l h) k)

theorem damped_lazy_top (p k : Nat) : dampedLazy (1:K) p k=1 := by
  have hp:∀n:Nat,(1:K)^n=1 := by
    intro n
    induction n with
    | zero => simp only [Semiring.pow_zero]
    | succ n ih => rw [Semiring.pow_succ,ih,Semiring.one_mul]
  have h:lazyWeight (1:K)=1 := by
    unfold lazyWeight
    have ne:(2:K)≠0 := by grind
    have he:(2:K)*(2:K)⁻¹=1 := Field.mul_inv_cancel ne
    rw [Field.div_eq_mul_inv]
    grind only
  unfold dampedLazy
  rw [h,hp,hp]
  grind only

/-- Unlike two adjacent powers, the lazy positive filter also damps
near-negative-peripheral eigenvalues at a geometric rate whenever
the positive spectral gap is isolated. -/
theorem damped_lazy_gap (l delta : K) (h0:-1≤l) (h1:l≤1)
    (hd:0<delta) (hgap:l≤1-delta) (p k : Nat) :
    dampedLazy l p k≤(lazyWeight (1-delta))^k := by
  have h2:=lazy_monotone l (1-delta) hgap
  have ln:=lazy_nonneg l h0
  have p1:=nonnegative_power_monotone _ _ ln h2 k
  have p2:=square_power_bound l h0 h1 p
  have p3:=OrderedRing.mul_le_mul_of_nonneg_right p2 (radius_power_nonneg _ ln k)
  rw [Semiring.one_mul] at p3
  exact IsPreorder.le_trans _ _ _ p3 p1

theorem damped_lazy_even_prefix_bound (l : K) (h0:-1≤l) (h1:l≤1) (p k : Nat) :
    dampedLazy l p k≤(l^p)^2 := by
  have h:=nonnegative_power_monotone _ 1 (lazy_nonneg l h0) (lazy_le_one l h1) k
  have he:∀n:Nat,(1:K)^n=1 := by
    intro n
    induction n with
    | zero => simp only [Semiring.pow_zero]
    | succ n ih => rw [Semiring.pow_succ,ih,Semiring.one_mul]
  rw [he k] at h
  have q:=OrderedRing.mul_le_mul_of_nonneg_left h
    (OrderedRing.sq_nonneg (a:=l^p))
  simpa only [dampedLazy,Semiring.mul_one] using q

/-- Finite coercive residual estimate, in squared norms. The input
lower form is the actual spectral-complement coercivity, and y is
the true residual on that complement. No simplicity premise. -/
theorem coercive_residual_norm {n : Nat} (x y : Fin n→K)
    (g : K) (hg : 0<g) (hf : g*normSq x≤dotF x y) :
    g^2*normSq x≤normSq y := by
  have hx:=normSq_nonneg x
  have hy:=normSq_nonneg y
  by_cases h : normSq x=0
  · rw [h,Semiring.mul_zero]; exact hy
  · have hx':0<normSq x := by grind
    have fn:=OrderedRing.mul_nonneg (Preorder.le_of_lt hg) hx
    have fd:0≤dotF x y := by grind
    have a:=OrderedRing.mul_le_mul_of_nonneg_right hf fn
    have b:=OrderedRing.mul_le_mul_of_nonneg_left hf fd
    have c:=finite_cauchy x y
    have v : (g*normSq x)^2≤normSq x*normSq y := by grind only
    by_cases q:g^2*normSq x≤normSq y
    · exact q
    · have q':normSq y<g^2*normSq x := by grind
      have hlt:=OrderedRing.mul_lt_mul_of_pos_left q' hx'
      grind

/-- A spectral-complement residual certificate yields the actual
distance upper using a verified pressure lower and complement upper. -/
theorem complement_residual_ratio (L U R eps q : K)
    (hg:0<L-U) (hr:(L-U)*q≤R+eps) :
    q≤(R+eps)/(L-U) := by
  have hn:L-U≠0 := by grind
  have hi:0<(L-U)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hg
  have e:(L-U)*(L-U)⁻¹=1 := Field.mul_inv_cancel hn
  have z:=OrderedRing.mul_le_mul_of_nonneg_right hr (Preorder.le_of_lt hi)
  rw [Field.div_eq_mul_inv]
  grind only

/-- From an actual lower on all vectors in a numerical near-top
subspace, an error on its complement implies actual source-free
corner occupation. t is the projected norm of the true principal
vector, q its missing component, a the near-top component norm. -/
theorem actual_corner_lower (sigma delta q a t : K)
    (hs:0≤sigma) (hq:q≤delta) (ha:1-q≤a)
    (htriangle:sigma*a≤t+q) :
    sigma*(1-delta)-delta≤t := by
  have e:1-delta≤a := by grind
  have w:=OrderedRing.mul_le_mul_of_nonneg_left e hs
  grind

theorem actual_corner_square_positive (sigma delta q a t : K)
    (hs:0≤sigma) (hq:q≤delta) (ha:1-q≤a)
    (htriangle:sigma*a≤t+q)
    (hp:0<sigma*(1-delta)-delta) :
    0<t ∧ (sigma*(1-delta)-delta)^2≤t^2 := by
  have h:=actual_corner_lower sigma delta q a t hs hq ha htriangle
  have ht:0<t := by grind
  have u:=OrderedRing.mul_le_mul_of_nonneg_right h (Preorder.le_of_lt hp)
  have v:=OrderedRing.mul_le_mul_of_nonneg_left h (Preorder.le_of_lt ht)
  constructor
  · exact ht
  · grind

theorem actual_corner_upper (sigma delta q a t : K)
    (hs:0≤sigma) (hq:q≤delta) (ha:a≤1) (h:t≤sigma*a+q) :
    t≤sigma+delta := by
  have he:=OrderedRing.mul_le_mul_of_nonneg_left ha hs
  rw [Semiring.mul_one] at he
  grind

/-- Uniform finite-basis trace error (the repeated scalar is exactly
rank times the single operator-norm error). -/
def repeatScalar (d : K) : Nat→K
  | 0=>0
  | n+1=>repeatScalar d n+d

theorem sumF_const_repeated (n : Nat) (a : K) :
    sumF n (fun _=>a)=repeatScalar a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumF,repeatScalar,ih]
    grind only

theorem finite_trace_error {n : Nat} (f g : Fin n→K) (delta : K)
    (h : ∀i,f i-g i≤delta) :
    sumF n f-sumF n g≤repeatScalar delta n := by
  have e : sumF n (fun i=>f i-g i)=sumF n f-sumF n g := by
    have h1 : (fun i=>f i-g i)=(fun i=>f i+(-1)*g i) := by
      funext i; grind only
    rw [h1,sumF_add,sumF_mul_left]
    grind only
  rw [←e,←sumF_const_repeated]
  exact sumF_mono n _ _ h

#print axioms damped_lazy_nonneg
#print axioms damped_lazy_top
#print axioms damped_lazy_gap
#print axioms damped_lazy_even_prefix_bound
#print axioms coercive_residual_norm
#print axioms complement_residual_ratio
#print axioms actual_corner_square_positive
#print axioms actual_corner_upper
#print axioms finite_trace_error
end LQG.SpinFoam.PrincipalGramAlgebra
