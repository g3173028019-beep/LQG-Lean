import Lean

/-! Real finite Gram/compression algebra for the physical radial-zero
theta and coherent-frame arguments. Complex carriers can be realified
into paired real coordinates; the analytic contact/orbit injectivity
and physical block identities are premises of the companion proof,
not asserted by these finite linear theorems. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def sumF : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + sumF n (fun i => f i.succ)

theorem sumF_zero (n : Nat) : sumF n (fun _ => (0:K))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumF, ih]; grind only

theorem sumF_add (n : Nat) (f g : Fin n → K) :
    sumF n (fun i => f i+g i)=sumF n f+sumF n g := by
  induction n with
  | zero => simp only [sumF]; grind only
  | succ n ih => simp only [sumF, ih]; grind only

theorem sumF_mul_left (n : Nat) (a : K) (f : Fin n → K) :
    sumF n (fun i => a*f i)=a*sumF n f := by
  induction n with
  | zero => simp only [sumF]; grind only
  | succ n ih => simp only [sumF, ih]; grind only

theorem sumF_mul_right (n : Nat) (a : K) (f : Fin n → K) :
    sumF n (fun i => f i*a)=sumF n f*a := by
  have E : (fun i=>f i*a)=(fun i=>a*f i) := by funext i; grind only
  rw [E, sumF_mul_left]
  grind only

theorem sumF_swap (m n : Nat) (f : Fin m → Fin n → K) :
    sumF m (fun i => sumF n (f i))=sumF n (fun j => sumF m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumF, sumF_zero]
  | succ m ih =>
    simp only [sumF]
    rw [ih]
    rw [sumF_add]

theorem sumF_nonneg (n : Nat) (f : Fin n → K) (h : ∀ i, 0≤f i) :
    0≤sumF n f := by
  induction n with
  | zero => simp only [sumF]; grind
  | succ n ih =>
    have h0:=h 0
    have htail:=ih (fun i=>f i.succ) (fun i=>h i.succ)
    simp only [sumF]
    grind

theorem sumF_mono (n : Nat) (f g : Fin n → K) (h : ∀ i, f i≤g i) :
    sumF n f≤sumF n g := by
  induction n with
  | zero => simp only [sumF]; grind
  | succ n ih =>
    have h0:=h 0
    have ht:=ih (fun i=>f i.succ) (fun i=>g i.succ) (fun i=>h i.succ)
    simp only [sumF]
    grind

theorem sumF_eq_zero_iff (n : Nat) (f : Fin n → K) (h : ∀i,0≤f i) :
    sumF n f=0 ↔ ∀ i, f i=0 := by
  constructor
  · induction n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ n ih =>
      intro he i
      have h0:=h 0
      have ht:=sumF_nonneg n (fun i=>f i.succ) (fun i=>h i.succ)
      simp only [sumF] at he
      have e0:f 0=0 := by grind
      have e1:sumF n (fun i=>f i.succ)=0 := by grind
      refine Fin.cases e0 ?_ i
      intro k
      exact ih (fun i=>f i.succ) (fun i=>h i.succ) e1 k
  · intro he
    have e : f=(fun _=>0) := funext he
    rw [e, sumF_zero]

def dotF {n : Nat} (x y : Fin n → K) : K :=
  sumF n (fun i => x i*y i)

def normSq {n : Nat} (x : Fin n → K) : K :=
  sumF n (fun i => (x i)^2)

theorem normSq_nonneg {n : Nat} (x : Fin n → K) : 0≤normSq x :=
  sumF_nonneg n _ (fun i=>OrderedRing.sq_nonneg (a:=x i))

theorem normSq_zero_iff {n : Nat} (x : Fin n → K) :
    normSq x=0 ↔ x=(fun _=>0) := by
  constructor
  · intro h
    have e:∀ i,(x i)^2=0 :=
      (sumF_eq_zero_iff n _ (fun i=>OrderedRing.sq_nonneg (a:=x i))).mp h
    funext i
    have q:=e i
    grind
  · intro h
    rw [h]
    unfold normSq
    have e : (fun (_:Fin n) => (0:K)^2)=(fun _=>0) := by funext i; grind only
    rw [e,sumF_zero]

theorem normSq_pos {n : Nat} (x : Fin n → K) (h : x≠(fun _=>0)) :
    0<normSq x := by
  have hn:=normSq_nonneg x
  have hz: normSq x≠0 := fun a=>h ((normSq_zero_iff x).mp a)
  grind

def analysis {m n : Nat} (A : Fin m → Fin n → K) (x : Fin n → K) : Fin m → K :=
  fun i => dotF (A i) x

def adjoint {m n : Nat} (A : Fin m → Fin n → K) (y : Fin m → K) : Fin n → K :=
  fun j => sumF m (fun i=>A i j*y i)

def gramOp {m n : Nat} (A : Fin m → Fin n → K) (x : Fin n → K) : Fin n → K :=
  adjoint A (analysis A x)

def faithful {m n : Nat} (A : Fin m → Fin n → K) : Prop :=
  ∀ x, analysis A x=(fun _=>0) → x=(fun _=>0)

theorem adjoint_pair {m n : Nat} (A : Fin m → Fin n → K)
    (x : Fin n → K) (y : Fin m → K) :
    dotF x (adjoint A y) = dotF (analysis A x) y := by
  unfold dotF adjoint analysis
  have h1 : sumF n (fun i=> x i * sumF m (fun j=>A j i*y j)) =
      sumF n (fun i=>sumF m (fun j=>x i*(A j i*y j))) := by
    apply congrArg (sumF n)
    funext i
    exact (sumF_mul_left m (x i) _).symm
  rw [h1,sumF_swap]
  apply congrArg (sumF m)
  funext j
  unfold dotF
  rw [← sumF_mul_right]
  apply congrArg (sumF n)
  funext i
  grind only

theorem dot_self {n : Nat} (x : Fin n→K) : dotF x x=normSq x := by
  unfold dotF normSq
  apply congrArg (sumF n)
  funext i
  grind only

theorem gram_energy {m n : Nat} (A : Fin m→Fin n→K) (x : Fin n→K) :
    dotF x (gramOp A x)=normSq (analysis A x) := by
  rw [gramOp,adjoint_pair,dot_self]

theorem gram_nonneg {m n : Nat} (A : Fin m→Fin n→K) (x : Fin n→K) :
    0≤dotF x (gramOp A x) := by
  rw [gram_energy]
  exact normSq_nonneg _

theorem gram_energy_zero_iff {m n : Nat} (A : Fin m→Fin n→K) (x : Fin n→K) :
    dotF x (gramOp A x)=0 ↔ analysis A x=(fun _=>0) := by
  rw [gram_energy,normSq_zero_iff]

theorem gram_kernel_iff {m n : Nat} (A : Fin m→Fin n→K) (x : Fin n→K) :
    gramOp A x=(fun _=>0) ↔ analysis A x=(fun _=>0) := by
  constructor
  · intro h
    apply (gram_energy_zero_iff A x).mp
    rw [h]
    unfold dotF
    have e : (fun i=>x i*(0:K))=(fun _=>0) := by funext i; grind only
    rw [e,sumF_zero]
  · intro h
    unfold gramOp
    rw [h]
    funext j
    unfold adjoint
    have e : (fun i=>A i j*(0:K))=(fun _=>0) := by funext i; grind only
    rw [e,sumF_zero]

theorem gram_strict {m n : Nat} (A : Fin m→Fin n→K) (hA : faithful A)
    (x : Fin n→K) (hx : x≠(fun _=>0)) :
    0<dotF x (gramOp A x) := by
  rw [gram_energy]
  apply normSq_pos
  intro h
  exact hx (hA x h)

/-- Actual Loewner-to-injectivity transfer used by the theta comparison. -/
theorem strict_dominated_gram {m n : Nat} (A : Fin m→Fin n→K) (hA : faithful A)
    (Q : (Fin n→K)→K) (c : K) (hc : 0<c)
    (hQ : ∀x, c*normSq (analysis A x)≤Q x) (x : Fin n→K) (hx : x≠(fun _=>0)) :
    0<Q x := by
  have h1:0<normSq (analysis A x) := normSq_pos _ (fun e=>hx (hA x e))
  have h2:=OrderedRing.mul_pos hc h1
  have h3:=hQ x
  grind

def composeRows {p m n : Nat} (A : Fin p→Fin m→K) (B : Fin m→Fin n→K) :
    Fin p→Fin n→K := fun i j=>sumF m (fun k=>A i k*B k j)

theorem compose_analysis {p m n : Nat} (A : Fin p→Fin m→K) (B : Fin m→Fin n→K)
    (x : Fin n→K) :
    analysis (composeRows A B) x=analysis A (analysis B x) := by
  funext i
  unfold analysis dotF composeRows
  have h : sumF n (fun j=>sumF m (fun k=>A i k*B k j)*x j)=
      sumF n (fun j=>sumF m (fun k=>(A i k*B k j)*x j)) := by
    apply congrArg (sumF n)
    funext j
    exact (sumF_mul_right m (x j) _).symm
  rw [h,sumF_swap]
  apply congrArg (sumF m)
  funext k
  rw [← sumF_mul_left]
  apply congrArg (sumF n)
  funext j
  grind only

theorem faithful_compression {p m n : Nat} (A : Fin p→Fin m→K) (B : Fin m→Fin n→K)
    (hA : faithful A) (hB : faithful B) :
    faithful (composeRows A B) := by
  intro x hx
  rw [compose_analysis] at hx
  exact hB x (hA (analysis B x) hx)

theorem compressed_gram_strict {p m n : Nat} (A : Fin p→Fin m→K) (B : Fin m→Fin n→K)
    (hA : faithful A) (hB : faithful B) (x : Fin n→K) (hx : x≠(fun _=>0)) :
    0<dotF x (gramOp (composeRows A B) x) := by
  exact gram_strict _ (faithful_compression A B hA hB) x hx

/-- Tensoring genuine local faithful Gram analyses, finitely many
indices at a time; no entrywise-positive assumption is made. -/
def tensorAnalysis {p q m n : Nat} (A : Fin p→Fin m→K) (B : Fin q→Fin n→K)
    (x : Fin m→Fin n→K) : Fin p→Fin q→K :=
  fun i j => analysis A (fun k=>analysis B (x k) j) i

theorem tensor_analysis_faithful {p q m n : Nat}
    (A : Fin p→Fin m→K) (B : Fin q→Fin n→K)
    (hA : faithful A) (hB : faithful B) (x : Fin m→Fin n→K)
    (h : ∀ i j, tensorAnalysis A B x i j=0) :
    ∀ k l, x k l=0 := by
  have hRow : ∀ j, (fun k => analysis B (x k) j)=(fun _=>0) := by
    intro j
    apply hA
    funext i
    exact h i j
  intro k l
  have hb:analysis B (x k)=(fun _=>0) := by
    funext j
    exact congrFun (hRow j) k
  exact congrFun (hB (x k) hb) l

def tensorEnergy {p q m n : Nat} (A : Fin p→Fin m→K) (B : Fin q→Fin n→K)
    (x : Fin m→Fin n→K) : K :=
  sumF p (fun i=>normSq (tensorAnalysis A B x i))

theorem tensor_energy_strict {p q m n : Nat}
    (A : Fin p→Fin m→K) (B : Fin q→Fin n→K)
    (hA : faithful A) (hB : faithful B) (x : Fin m→Fin n→K) (hx : x≠(fun _ _=>0)) :
    0<tensorEnergy A B x := by
  unfold tensorEnergy
  have hn:=sumF_nonneg p (fun i=>normSq (tensorAnalysis A B x i)) (fun i=>normSq_nonneg _)
  have hz : sumF p (fun i=>normSq (tensorAnalysis A B x i))≠0 := by
    intro e
    have e1 := (sumF_eq_zero_iff p _ (fun i=>normSq_nonneg (tensorAnalysis A B x i))).mp e
    have e2 : ∀i j,tensorAnalysis A B x i j=0 := by
      intro i j
      exact congrFun ((normSq_zero_iff _).mp (e1 i)) j
    apply hx
    funext k l
    exact tensor_analysis_faithful A B hA hB x e2 k l
  grind

#print axioms gram_kernel_iff
#print axioms compressed_gram_strict
#print axioms tensor_energy_strict
end LQG.SpinFoam.PrincipalGramAlgebra
