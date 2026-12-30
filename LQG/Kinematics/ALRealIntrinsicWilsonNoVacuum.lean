import LQG.Kinematics.ALIntrinsicWilsonCenterFlip
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic
/-! The intrinsic positive-spin circle pairing permutes the actual
Hilbert norm. The missing vacuum row is forced by Bessel even
before one asks for a Hamiltonian. Ordinary pinned Mathlib source. -/
noncomputable section
namespace LQG.Kinematics.RealMarkedWilson
open LQG.Kinematics.RelationalWilson
def switch (I:Type*):I×ℕ ≃ I×ℕ where
 toFun x:=(x.1,partner x.2)
 invFun x:=(x.1,partner x.2)
 left_inv:=by rintro ⟨i,k⟩;simp [involutive]
 right_inv:=by rintro ⟨i,k⟩;simp [involutive]
theorem norm_law {I:Type*}(v:I×ℕ→ℂ):
 (∑' q:I×ℕ,‖v ((switch I) q)‖^2)=∑' q:I×ℕ,‖v q‖^2:=
 (switch I).tsum_eq (fun q=>‖v q‖^2)
theorem no_uniform_vacuum_row {H I:Type*}[Infinite I][NormedAddCommGroup H]
 [InnerProductSpace ℂ H][CompleteSpace H](L:H→L[ℂ]H)(s:I→H)(orth:Orthonormal ℂ s)
 (vac:H)(c:ℝ)(same:∀i,‖inner ℂ (L (s i)) vac‖^2=c):c=0:=by
 have summ:=orth.inner_products_summable (L.adjoint vac)
 have u:Summable (fun _:I=>c):=summ.congr (fun i=>by rw [L.adjoint_inner_right];exact same i)
 by_contra hn
 exact not_finite I (Finite.of_summable_const hn u)
end LQG.Kinematics.RealMarkedWilson
