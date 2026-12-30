import LQG.Canonical.HLLNativeFiniteWords

/-! Exact compression of the Gaussian scalar adjoint square, when
the true Gauss inclusion preserves the original scalar image. This
is the operator ordering used in the previous scalar-domain proof. -/
namespace LQG.Canonical.HLLSquareCompression
open scoped InnerProductSpace
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
noncomputable section
variable {H G I K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (b : HilbertBasis I ℂ H) (bg : HilbertBasis K ℂ G)
variable (J : spinCore bg →ₗ[ℂ] spinCore b) (P : spinCore b →ₗ[ℂ] spinCore bg)
variable (hp : ∀ x y,inner ℂ (J x : H) y.val=inner ℂ x.val (P y : G))

theorem alpha_zero_forward (C : Word b) (D : Fin 3→Word b) (x : spinCore b) :
    (hllMMinus 0 C D).forward x=C.backward (C.forward x) := by
  simp [hllMMinus,sub,add,scale,comp,adj]

theorem compress_gaussian_square (C : Word b) (D : Fin 3→Word b)
    (hg : ∀ x, J ((gaussWord bg J P hp C).forward x) = C.forward (J x))
    (x : spinCore bg) :
    (gaussWord bg J P hp (hllMMinus 0 C D)).forward x =
      (comp (adj (gaussWord bg J P hp C)) (gaussWord bg J P hp C)).forward x := by
  change P ((hllMMinus 0 C D).forward (J x)) =
    P (C.backward (J ((gaussWord bg J P hp C).forward x)))
  rw [alpha_zero_forward,hg]

#print axioms compress_gaussian_square
end
end LQG.Canonical.HLLSquareCompression
