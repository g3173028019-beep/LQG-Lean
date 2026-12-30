import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! The actual normalized tetrahedral-tag contraction: every edge index
occurs at two DISTINCT incident tensors, each component is one physical
orthonormal tag, and each extra boundary state is one additional tensor.
Independent finite tag sets can be zero-padded into a common finite type.
The proof repeatedly applies the actual two-factor Cauchy inequality
and preserves Frobenius norms, allowing graphs with cycles. -/
namespace LQG.SpinFoam.RepairTagNetworkFrobenius
open Finset
noncomputable section

variable {V A : Type*} [Fintype V] [Fintype A] [Inhabited A]
abbrev Tags (n : ℕ) (A : Type*) := Fin n→A
abbrev Tensor (n : ℕ) (V A : Type*) := V → Tags n A → ℝ

/-- Data use only the actual tag slots of the tensor's incident edges. -/
def respects {n : ℕ} (u v : Fin n→V) (f : Tensor n V A) : Prop :=
  ∀ a x y, (∀ e, (u e=a ∨ v e=a) → x e=y e) → f a x=f a y

def allowed {n : ℕ} (u v : Fin n→V) (a : V) (x : Tags n A) : Prop :=
  ∀ i, u i=a ∨ v i=a ∨ x i=default

/-- Exact Frobenius norm, with nonincident coordinates fixed to one
dummy value rather than summed as fake tag multiplicities. -/
def sqNorm {n : ℕ} (u v : Fin n→V) (f : Tensor n V A) (a : V) : ℝ := by
  classical
  exact ∑ x : Tags n A, if allowed u v a x then (f a x)^2 else 0

def frob {n : ℕ} (u v : Fin n→V) (f : Tensor n V A) (a : V) : ℝ :=
  Real.sqrt (sqNorm u v f a)

lemma sqNorm_nonneg {n : ℕ} (u v : Fin n→V) (f : Tensor n V A) (a : V) :
    0≤sqNorm u v f a := by
  classical
  apply sum_nonneg
  intro x _
  split_ifs <;> positivity

/-- Eliminate one existing edge tag; the two endpoints take their
actual marginal L² norms, all other tensors are untouched. -/
def reduce {n : ℕ} (u v : Fin (n+1)→V) (f : Tensor (n+1) V A) :
    Tensor n V A := by
  classical
  exact fun a x =>
    if u 0=a ∨ v 0=a then Real.sqrt (∑ i : A, (f a (Fin.cons i x))^2)
    else f a (Fin.cons default x)

lemma reduce_nonneg {n : ℕ} (u v : Fin (n+1)→V) (f : Tensor (n+1) V A)
    (hf : ∀ a x,0≤f a x) (a : V) (x : Tags n A) :
    0≤reduce u v f a x := by
  classical
  unfold reduce
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact hf _ _

lemma reduce_respects {n : ℕ} (u v : Fin (n+1)→V) (f : Tensor (n+1) V A)
    (hf : respects u v f) :
    respects (Fin.tail u) (Fin.tail v) (reduce u v f) := by
  classical
  intro a x y hxy
  have he (i : A) : f a (Fin.cons i x)=f a (Fin.cons i y) := by
    apply hf
    intro e
    refine Fin.cases ?_ (fun j => ?_) e
    · intro _; simp
    · intro he
      simpa using hxy j he
  unfold reduce
  split_ifs
  · simp_rw [he]
  · exact he _

lemma sum_cons {n : ℕ} (F : Tags (n+1) A→ℝ) :
    (∑ x : Tags (n+1) A,F x)=∑ y : Tags n A,∑ i : A,F (Fin.cons i y) := by
  classical
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) (fun q => F (Fin.cons q.1 q.2)) F
    (fun q => rfl), Fintype.sum_prod_type, sum_comm]

lemma allowed_cons {n : ℕ} (u v : Fin (n+1)→V) (a : V) (i : A) (x : Tags n A) :
    allowed u v a (Fin.cons i x) ↔
      (u 0=a ∨ v 0=a ∨ i=default) ∧ allowed (Fin.tail u) (Fin.tail v) a x := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa using h 0
    · intro j
      simpa [Fin.tail] using h j.succ
  · rintro ⟨h0,ht⟩ j
    refine Fin.cases ?_ (fun j=>?_) j
    · simpa using h0
    · simpa [Fin.tail] using ht j

lemma reduce_sqNorm {n : ℕ} (u v : Fin (n+1)→V) (f : Tensor (n+1) V A) (a : V) :
    sqNorm (Fin.tail u) (Fin.tail v) (reduce u v f) a = sqNorm u v f a := by
  classical
  unfold sqNorm
  rw [sum_cons]
  apply sum_congr rfl
  intro x _
  simp only [allowed_cons]
  by_cases ht : allowed (Fin.tail u) (Fin.tail v) a x
  · simp only [ht, and_true, if_true]
    unfold reduce
    split_ifs with h
    · have hv (i : A) : u 0=a ∨ v 0=a ∨ i=default := h.elim Or.inl (fun e => Or.inr (Or.inl e))
      simp only [hv,if_true,Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg (f a (Fin.cons i x))))]
    · have hv (i : A) : (u 0=a ∨ v 0=a ∨ i=default) ↔ i=default := by
        constructor
        · rintro (h1 | h2 | h3)
          · exact False.elim (h (Or.inl h1))
          · exact False.elim (h (Or.inr h2))
          · exact h3
        · exact fun e => Or.inr (Or.inr e)
      simp [hv]
  · simp [ht]

/-- Exact product decomposition at two distinct actual incidences. -/
private theorem split_two [DecidableEq V] (g : V→ℝ) {a b : V} (hab : a≠b) :
    (∏ c : V,g c)=g a*g b*(∏ c ∈ ((univ : Finset V).erase a).erase b,g c) := by
  classical
  rw [← mul_prod_erase univ g (mem_univ a)]
  rw [← mul_prod_erase (univ.erase a) g (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)]
  ring

lemma eliminate_one {n : ℕ} (u v : Fin (n+1)→V) (f : Tensor (n+1) V A)
    (huv : u 0 ≠ v 0) (hf : respects u v f) (hn : ∀ a x,0≤f a x)
    (x : Tags n A) :
    (∑ i : A, ∏ a : V, f a (Fin.cons i x)) ≤ ∏ a : V, reduce u v f a x := by
  classical
  let a := u 0
  let b := v 0
  let R := ((univ : Finset V).erase a).erase b
  have hconst (c : V) (hc : c∈R) (i : A) :
      f c (Fin.cons i x)=f c (Fin.cons default x) := by
    have hc1 : c≠b := (mem_erase.mp hc).1
    have hc2 : c≠a := (mem_erase.mp (mem_erase.mp hc).2).1
    apply hf
    intro e
    refine Fin.cases ?_ (fun j => by simp) e
    intro h
    exact False.elim (h.elim (fun z=>hc2 z.symm) (fun z=>hc1 z.symm))
  let K := ∏ c ∈ R,f c (Fin.cons default x)
  have hk : 0≤K := prod_nonneg (fun c _=>hn _ _)
  have eq (i : A) :
      (∏ c : V,f c (Fin.cons i x))=f a (Fin.cons i x)*f b (Fin.cons i x)*K := by
    rw [split_two _ huv]
    apply congrArg (fun y => f a (Fin.cons i x)*f b (Fin.cons i x)*y)
    exact prod_congr rfl (fun c hc=>hconst c hc i)
  simp_rw [eq, ← sum_mul]
  rw [split_two _ huv]
  have ha : reduce u v f a x=Real.sqrt (∑ i : A,(f a (Fin.cons i x))^2) := by
    simp [reduce,a]
  have hb : reduce u v f b x=Real.sqrt (∑ i : A,(f b (Fin.cons i x))^2) := by
    simp [reduce,b]
  rw [ha,hb]
  have heq : (∏ c ∈ R,reduce u v f c x)=K := by
    apply prod_congr rfl
    intro c hc
    have hc1 : c≠b := (mem_erase.mp hc).1
    have hc2 : c≠a := (mem_erase.mp (mem_erase.mp hc).2).1
    exact if_neg (not_or.mpr ⟨hc2.symm,hc1.symm⟩)
  change _ ≤ _ * _ * (∏ c ∈ R,reduce u v f c x)
  rw [heq]
  exact mul_le_mul_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt univ _ _) hk

/-- True absolute contraction of all orthonormal tag indices on the
full incidence graph, including crossed or cyclic edges. No dimension
factor for unincident indices. -/
theorem network_frobenius (n : ℕ) (u v : Fin n→V) (f : Tensor n V A)
    (huv : ∀ i,u i≠v i) (hf : respects u v f) (hn : ∀ a x,0≤f a x) :
    (∑ x : Tags n A, ∏ a : V,f a x) ≤ ∏ a : V,frob u v f a := by
  classical
  induction n with
  | zero =>
    have h (x : Tags 0 A) : x=Fin.elim0 := by funext i; exact Fin.elim0 i
    have hsum (a : V) : sqNorm u v f a=(f a Fin.elim0)^2 := by
      unfold sqNorm
      simp [allowed,h]
    have hq (a : V) : frob u v f a=f a Fin.elim0 := by
      rw [frob,hsum,Real.sqrt_sq_eq_abs,abs_of_nonneg (hn _ _)]
    simp_rw [hq]
    simp [h]
  | succ n ih =>
    rw [sum_cons]
    apply (sum_le_sum (fun x _=>eliminate_one u v f (huv 0) hf hn x)).trans
    have ht := ih (Fin.tail u) (Fin.tail v) (reduce u v f)
      (fun i=>huv i.succ) (reduce_respects u v f hf) (reduce_nonneg u v f hn)
    have heq (a : V) :
        frob (Fin.tail u) (Fin.tail v) (reduce u v f) a=frob u v f a := by
      unfold frob
      rw [reduce_sqNorm]
    simpa only [heq] using ht

#print axioms reduce_sqNorm
#print axioms eliminate_one
#print axioms network_frobenius
end
end LQG.SpinFoam.RepairTagNetworkFrobenius
