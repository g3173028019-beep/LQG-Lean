import LQG.Canonical.HLLActualGaussianKernel
import LQG.Canonical.HLLSquareCompression

namespace LQG.Canonical.HLLGaussSquareClosure
open scoped InnerProductSpace LinearPMap
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLClosedGraphCutLimit LQG.Canonical.HLLActualGaussianKernel
open LQG.Canonical.HLLSquareCompression
noncomputable section
variable {H G I K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (b : HilbertBasis I ℂ H) (bg : HilbertBasis K ℂ G)
variable (J : spinCore bg →ₗ[ℂ] spinCore b) (P : spinCore b →ₗ[ℂ] spinCore bg)
variable (hp : ∀ x y,inner ℂ (J x : H) y.val=inner ℂ x.val (P y : G))

theorem word_same_forward (A B : Word bg) (he : ∀ x,A.forward x=B.forward x) :
    T0 bg A=T0 bg B := by
  refine LinearPMap.ext (f:=T0 bg A) (g:=T0 bg B) rfl ?_
  intro x hx hy
  exact ((word_reconstruction A ⟨x,hx⟩).1.trans (congrArg Subtype.val (he ⟨x,hx⟩))).trans
    ((word_reconstruction B ⟨x,hy⟩).1.symm)

/-- The genuine Gaussian source zero-domain conclusion follows from
the actual Gauss-restriction square equality, not ESA of the scalar. -/
theorem gauss_closed_scalar_zero (M C : Word b) (D : Fin 3 → Word b)
    (hM : M=hllMMinus 0 C D)
    (hC : ∀ x,J ((gaussWord bg J P hp C).forward x)=C.forward (J x))
    (x : G) (hx : (x,0)∈(T0 bg (gaussWord bg J P hp M)).closure.graph) :
    (x,0)∈(T0 bg (gaussWord bg J P hp C)).closure.graph := by
  rw [hM] at hx
  let A := gaussWord bg J P hp C
  have he : T0 bg (gaussWord bg J P hp (hllMMinus 0 C D)) = T0 bg (comp (adj A) A) :=
    word_same_forward bg _ _ (compress_gaussian_square b bg J P hp C D hC)
  rw [he] at hx
  exact native_square_closed_zero bg A x hx

#print axioms gauss_closed_scalar_zero
end
end LQG.Canonical.HLLGaussSquareClosure
