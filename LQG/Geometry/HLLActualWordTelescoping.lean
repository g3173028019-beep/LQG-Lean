import LQG.Canonical.HLLNativeFiniteWords

/-! Exact original full HLL word telescoping used by the CP18
regular-volume semiclassical proxy proof. This uses the existing true
finite-core Word constructors, no projections between word factors. -/
namespace LQG.Geometry.HLLActualWordTelescoping
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open Finset
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} {b : HilbertBasis ι ℂ H}

abbrev AEnd (b : HilbertBasis ι ℂ H) := Module.End ℂ (spinCore b)
def fwdMat (A : WordMat b) : Matrix (Fin 2) (Fin 2) (AEnd b) :=
  fun i j => (A i j).forward


@[simp] theorem fw_sub (A B : Word b) :
    (sub A B).forward=A.forward-B.forward := by
  ext x; simp [sub,add,scale,sub_eq_add_neg]
@[simp] theorem bw_sub (A B : Word b) :
    (sub A B).backward=A.backward-B.backward := by
  ext x; simp [sub,add,scale,sub_eq_add_neg]
@[simp] theorem fw_comp (A B : Word b) : (comp A B).forward=A.forward*B.forward := rfl
@[simp] theorem fw_adj (A : Word b) : (adj A).forward=A.backward := rfl
@[simp] theorem fw_scale (c : ℂ) (A : Word b) : (scale c A).forward=c • A.forward := rfl
@[simp] theorem fw_sum {J : Type*} [Fintype J] (A : J→Word b) :
    (sumW A).forward=∑ j,(A j).forward := rfl
@[simp] theorem fw_zero : (zero b).forward=0 := by simp [zero,scale]

theorem fwd_matMul (A B : WordMat b) : fwdMat (matMul A B)=fwdMat A*fwdMat B := by
  ext i j
  simp [fwdMat,matMul,Matrix.mul_apply]

theorem fwd_matSub (A B : WordMat b) : fwdMat (matSub A B)=fwdMat A-fwdMat B := by
  ext i j
  simp [fwdMat,matSub]

theorem fwd_diag (V : Word b) :
    fwdMat (diagW V)=Matrix.diagonal (fun _ : Fin 2=>V.forward) := by
  ext i j
  by_cases h : i=j
  · subst j; simp [fwdMat,diagW,Matrix.diagonal]
  · simp [fwdMat,diagW,Matrix.diagonal,h]

theorem fwd_trace (A : WordMat b) : (traceW A).forward=Matrix.trace (fwdMat A) := rfl

theorem fwd_coframe (h hi : WordMat b) (V : Word b) :
    fwdMat (coframe h hi V) =
      fwdMat h*(fwdMat hi*Matrix.diagonal (fun _ : Fin 2=>V.forward)-
        Matrix.diagonal (fun _ : Fin 2=>V.forward)*fwdMat hi) := by
  rw [coframe,fwd_matMul,fwd_matSub,fwd_matMul,fwd_matMul,fwd_diag]

/-- The actual original coframe proxy mismatch is exactly the same
one-volume coframe with the actual volume difference. -/
theorem actual_coframe_difference (h hi : WordMat b) (V W : Word b) :
    fwdMat (coframe h hi V)-fwdMat (coframe h hi W)=fwdMat (coframe h hi (sub V W)) := by
  rw [fwd_coframe,fwd_coframe,fwd_coframe]
  have hD : Matrix.diagonal (fun _ : Fin 2=>(sub V W).forward)
      = Matrix.diagonal (fun _ : Fin 2=>V.forward)-Matrix.diagonal (fun _ : Fin 2=>W.forward) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · simp [hij,Matrix.diagonal]
  rw [hD]
  simp only [mul_sub,sub_mul]
  abel

/-- Exact global K commutator mismatch: both volume and complete
Euclidean scalar differences are retained in their actual order. -/
theorem actual_K_difference {Vtx : Type*} [Fintype Vtx] (hbar beta : ℂ)
    (C0 C1 V W : Vtx→Word b) :
    (hllK hbar beta C0 V).forward-(hllK hbar beta C1 W).forward =
      (hllK hbar beta (fun v=>sub (C0 v) (C1 v)) V).forward+
      (hllK hbar beta C1 (fun v=>sub (V v) (W v))).forward := by
  simp only [hllK,LQG.Canonical.HLLNativeFiniteWords.comm,fw_scale,fw_sub,fw_comp,fw_sum,sum_sub_distrib]
  simp only [mul_sub,sub_mul,smul_sub,smul_add]
  abel

/-- The complete Lorentz word's local summand is the exact triple
coframe product; all three change channels remain, no hidden
projection between either of the two actual K factors. -/
theorem actual_lorentz_trace_difference (h1 hi1 h2 hi2 h3 hi3 : WordMat b)
    (K K' V V' : Word b) :
    (traceW (matMul (matMul (coframe h1 hi1 K) (coframe h2 hi2 K)) (coframe h3 hi3 V))).forward-
      (traceW (matMul (matMul (coframe h1 hi1 K') (coframe h2 hi2 K')) (coframe h3 hi3 V'))).forward =
    (traceW (matMul (matMul (coframe h1 hi1 (sub K K')) (coframe h2 hi2 K)) (coframe h3 hi3 V))).forward+
    (traceW (matMul (matMul (coframe h1 hi1 K') (coframe h2 hi2 (sub K K'))) (coframe h3 hi3 V))).forward+
    (traceW (matMul (matMul (coframe h1 hi1 K') (coframe h2 hi2 K')) (coframe h3 hi3 (sub V V')))).forward := by
  simp only [fwd_trace,fwd_matMul,←actual_coframe_difference]
  rw [←Matrix.trace_sub,←Matrix.trace_add,←Matrix.trace_add]
  congr 1
  simp only [mul_sub,sub_mul]
  abel

/-- Exact full signed primitive: both original complete products
C†C and D†D preserve all shifted outputs. This is the actual adjoint
sum variation, not the squared compressed scalar. -/
theorem actual_signed_primitive_difference (alpha : ℂ) (C C' : Word b)
    (D D' : Fin 3→Word b) :
    (hllMMinus alpha C D).forward-(hllMMinus alpha C' D').forward =
      ((comp (adj (sub C C')) C).forward+(comp (adj C') (sub C C')).forward)-
      (alpha/4) • (∑ a : Fin 3,
        ((comp (adj (sub (D a) (D' a))) (D a)).forward+
        (comp (adj (D' a)) (sub (D a) (D' a))).forward)) := by
  have hD : (∑ a : Fin 3,
      ((comp (adj (sub (D a) (D' a))) (D a)).forward+
      (comp (adj (D' a)) (sub (D a) (D' a))).forward)) =
        (∑ a : Fin 3,(comp (adj (D a)) (D a)).forward)-
        (∑ a : Fin 3,(comp (adj (D' a)) (D' a)).forward) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    simp only [fw_comp,fw_adj,fw_sub,bw_sub,mul_sub,sub_mul]
    abel
  rw [hD]
  simp only [hllMMinus,fw_sub,fw_comp,fw_adj,fw_scale,fw_sum,bw_sub,mul_sub,sub_mul,smul_sub,smul_add]
  abel

theorem actual_euclidean_difference (beta kappa lp2 : ℂ) (h hi : Dir→WordMat b)
    (P : Dir→Dir→WordMat b) (V W : Word b) :
    (hllEuclidean beta kappa lp2 h hi P V).forward-
      (hllEuclidean beta kappa lp2 h hi P W).forward =
        (hllEuclidean beta kappa lp2 h hi P (sub V W)).forward := by
  simp only [hllEuclidean,fw_scale,fw_sum,fwd_trace,fwd_matMul,←actual_coframe_difference,
    mul_sub,Matrix.trace_sub,smul_sub,sum_sub_distrib]

theorem actual_vector_difference (a : Fin 3) (beta kappa lp2 : ℂ) (h hi : Dir→WordMat b)
    (P : Dir→Dir→WordMat b) (V W : Word b) :
    (hllVector a beta kappa lp2 h hi P V).forward-
      (hllVector a beta kappa lp2 h hi P W).forward =
        (hllVector a beta kappa lp2 h hi P (sub V W)).forward := by
  simp only [hllVector,fw_scale,fw_sum,fwd_trace,fwd_matMul,←actual_coframe_difference,
    mul_sub,Matrix.trace_sub,smul_sub,sum_sub_distrib]

#print axioms actual_euclidean_difference
#print axioms actual_vector_difference

#print axioms actual_coframe_difference
#print axioms actual_K_difference
#print axioms actual_lorentz_trace_difference
#print axioms actual_signed_primitive_difference
end
end LQG.Geometry.HLLActualWordTelescoping
