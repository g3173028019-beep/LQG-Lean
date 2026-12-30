import LQG.SpinFoam.PrincipalGramAlgebra

/-! Realification of the actual complex analysis/adjoint/Gram pairing.
This is the finite Hermitian kernel and strict compression statement
used for the physical complex cap and side intertwiner spaces. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem dotF_right_linear {n : Nat} (x y z : Fin n→K) (a b : K) :
    dotF x (fun i=>a*y i+b*z i)=a*dotF x y+b*dotF x z := by
  unfold dotF
  have e : (fun i=>x i*(a*y i+b*z i))=
      (fun i=>a*(x i*y i)+b*(x i*z i)) := by funext i; grind only
  rw [e,sumF_add,sumF_mul_left,sumF_mul_left]

theorem dotF_left_linear {n : Nat} (x y z : Fin n→K) (a b : K) :
    dotF (fun i=>a*x i+b*y i) z=a*dotF x z+b*dotF y z := by
  unfold dotF
  have e : (fun i=>(a*x i+b*y i)*z i)=
      (fun i=>a*(x i*z i)+b*(y i*z i)) := by funext i; grind only
  rw [e,sumF_add,sumF_mul_left,sumF_mul_left]

theorem dotF_add_right {n : Nat} (x y z : Fin n→K) :
    dotF x (fun i=>y i+z i)=dotF x y+dotF x z := by
  simpa only [Semiring.one_mul] using dotF_right_linear x y z 1 1

theorem dotF_sub_right {n : Nat} (x y z : Fin n→K) :
    dotF x (fun i=>y i-z i)=dotF x y-dotF x z := by
  have e : (fun i=>y i-z i)=(fun i=>1*y i+(-1)*z i) := by funext i; grind only
  rw [e,dotF_right_linear]
  grind only

theorem dotF_add_left {n : Nat} (x y z : Fin n→K) :
    dotF (fun i=>x i+y i) z=dotF x z+dotF y z := by
  simpa only [Semiring.one_mul] using dotF_left_linear x y z 1 1

theorem dotF_sub_left {n : Nat} (x y z : Fin n→K) :
    dotF (fun i=>x i-y i) z=dotF x z-dotF y z := by
  have e : (fun i=>x i-y i)=(fun i=>1*x i+(-1)*y i) := by funext i; grind only
  rw [e,dotF_left_linear]
  grind only

abbrev CVector (K : Type) (n : Nat) := (Fin n→K) × (Fin n→K)
abbrev CMatrix (K : Type) (m n : Nat) := (Fin m→Fin n→K) × (Fin m→Fin n→K)

def cZero (K : Type) [Field K] (n : Nat) : CVector K n :=
  (fun _=>0,fun _=>0)

def cAnalysis {m n : Nat} (A : CMatrix K m n) (x : CVector K n) : CVector K m :=
  (fun i=>analysis A.1 x.1 i-analysis A.2 x.2 i,
   fun i=>analysis A.1 x.2 i+analysis A.2 x.1 i)

def cAdjoint {m n : Nat} (A : CMatrix K m n) (y : CVector K m) : CVector K n :=
  (fun i=>adjoint A.1 y.1 i+adjoint A.2 y.2 i,
   fun i=>adjoint A.1 y.2 i-adjoint A.2 y.1 i)

def cInnerRe {n : Nat} (x y : CVector K n) : K :=
  dotF x.1 y.1+dotF x.2 y.2

def cNormSq {n : Nat} (x : CVector K n) : K :=
  normSq x.1+normSq x.2

def cGram {m n : Nat} (A : CMatrix K m n) (x : CVector K n) : CVector K n :=
  cAdjoint A (cAnalysis A x)

def cFaithful {m n : Nat} (A : CMatrix K m n) : Prop :=
  ∀ x, cAnalysis A x=cZero K m → x=cZero K n

theorem cAdjoint_pair {m n : Nat} (A : CMatrix K m n) (x : CVector K n) (y : CVector K m) :
    cInnerRe x (cAdjoint A y)=cInnerRe (cAnalysis A x) y := by
  simp only [cInnerRe,cAdjoint,cAnalysis,dotF_add_right,dotF_sub_right,
    dotF_add_left,dotF_sub_left,adjoint_pair]
  grind only

theorem cInnerRe_self {n : Nat} (x : CVector K n) : cInnerRe x x=cNormSq x := by
  simp only [cInnerRe,cNormSq,dot_self]

theorem cNormSq_nonneg {n : Nat} (x : CVector K n) : 0≤cNormSq x := by
  have h1:=normSq_nonneg x.1
  have h2:=normSq_nonneg x.2
  unfold cNormSq
  grind

theorem cNormSq_zero_iff {n : Nat} (x : CVector K n) :
    cNormSq x=0 ↔ x=cZero K n := by
  constructor
  · intro h
    have h1:=normSq_nonneg x.1
    have h2:=normSq_nonneg x.2
    unfold cNormSq at h
    have e1:normSq x.1=0 := by grind
    have e2:normSq x.2=0 := by grind
    exact Prod.ext ((normSq_zero_iff x.1).mp e1) ((normSq_zero_iff x.2).mp e2)
  · intro e
    rw [e]
    unfold cNormSq cZero
    have h : normSq (n:=n) (fun _=>(0:K))=0 := (normSq_zero_iff _).mpr rfl
    rw [h]
    grind only

theorem complex_gram_energy {m n : Nat} (A : CMatrix K m n) (x : CVector K n) :
    cInnerRe x (cGram A x)=cNormSq (cAnalysis A x) := by
  rw [cGram,cAdjoint_pair,cInnerRe_self]

theorem complex_gram_kernel_energy {m n : Nat} (A : CMatrix K m n) (x : CVector K n) :
    cInnerRe x (cGram A x)=0 ↔ cAnalysis A x=cZero K m := by
  rw [complex_gram_energy,cNormSq_zero_iff]

theorem complex_gram_strict {m n : Nat} (A : CMatrix K m n) (hA : cFaithful A)
    (x : CVector K n) (hx : x≠cZero K n) :
    0<cInnerRe x (cGram A x) := by
  rw [complex_gram_energy]
  have hn:=cNormSq_nonneg (cAnalysis A x)
  have hz : cNormSq (cAnalysis A x)≠0 :=
    fun e=>hx (hA x ((cNormSq_zero_iff _).mp e))
  grind

theorem complex_gram_comparison {m n : Nat} (A : CMatrix K m n) (hA : cFaithful A)
    (Q : CVector K n→K) (c : K) (hc : 0<c)
    (hQ : ∀x,c*cNormSq (cAnalysis A x)≤Q x) (x : CVector K n)
    (hx : x≠cZero K n) :
    0<Q x := by
  have h1 := complex_gram_strict A hA x hx
  rw [complex_gram_energy] at h1
  have h2:=OrderedRing.mul_pos hc h1
  have h3:=hQ x
  grind

theorem cAdjoint_zero {m n : Nat} (A : CMatrix K m n) :
    cAdjoint A (cZero K m)=cZero K n := by
  have z1 : adjoint A.1 (fun _=>0)=(fun _=>0) := by
    funext j
    unfold adjoint
    have e : (fun i=>A.1 i j*(0:K))=(fun _=>0) := by funext i; grind only
    rw [e,sumF_zero]
  have z2 : adjoint A.2 (fun _=>0)=(fun _=>0) := by
    funext j
    unfold adjoint
    have e : (fun i=>A.2 i j*(0:K))=(fun _=>0) := by funext i; grind only
    rw [e,sumF_zero]
  simp only [cAdjoint,cZero,z1,z2]
  apply Prod.ext <;> funext i <;> grind only

theorem cInnerRe_zero_right {n : Nat} (x : CVector K n) :
    cInnerRe x (cZero K n)=0 := by
  have e1:dotF x.1 (fun _=>0)=0 := by
    unfold dotF
    have e : (fun i=>x.1 i*(0:K))=(fun _=>0) := by funext i; grind only
    rw [e,sumF_zero]
  have e2:dotF x.2 (fun _=>0)=0 := by
    unfold dotF
    have e : (fun i=>x.2 i*(0:K))=(fun _=>0) := by funext i; grind only
    rw [e,sumF_zero]
  simp only [cInnerRe,cZero,e1,e2]
  grind only

theorem complex_gram_operator_kernel {m n : Nat} (A : CMatrix K m n) (x : CVector K n) :
    cGram A x=cZero K n ↔ cAnalysis A x=cZero K m := by
  constructor
  · intro h
    apply (complex_gram_kernel_energy A x).mp
    rw [h,cInnerRe_zero_right]
  · intro h
    rw [cGram,h,cAdjoint_zero]

theorem complex_compression_strict {p m n : Nat} (A : CMatrix K p m)
    (B : CMatrix K m n) (hA : cFaithful A) (hB : cFaithful B)
    (x : CVector K n) (hx : x≠cZero K n) :
    0<cInnerRe (cAnalysis B x) (cGram A (cAnalysis B x)) := by
  exact complex_gram_strict A hA _ (fun e=>hx (hB x e))

#print axioms complex_gram_operator_kernel
#print axioms complex_compression_strict

#print axioms cAdjoint_pair
#print axioms complex_gram_kernel_energy
#print axioms complex_gram_comparison
end LQG.SpinFoam.PrincipalGramAlgebra
