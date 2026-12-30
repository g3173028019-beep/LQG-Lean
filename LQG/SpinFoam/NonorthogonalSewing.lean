import LQG.SpinFoam.BasisIndependentSewing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The standard two-vertex pairing written in nonorthogonal SU(2) boundary
coordinates needs the inverse of their ordinary boundary Gram matrix. This
is a change of edge basis, *not* the KKL modification of the EPRL map. -/
namespace LQG.SpinFoam.Edge
open Complex Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem gram_resolution {s : Spins} (W : Matrix (Ix s) J ℂ)
    (inside : edgeProjector s * W = W)
    (spans : ∃ L : Matrix J (Ix s) ℂ, W*L=edgeProjector s)
    (indep : IsUnit (Wᴴ*W).det) :
    W*(Wᴴ*W)⁻¹*Wᴴ=edgeProjector s := by
  obtain ⟨L,hL⟩ := spans
  let Q := W*(Wᴴ*W)⁻¹*Wᴴ
  have hW : Q*W=W := by
    unfold Q
    rw [Matrix.mul_assoc _ Wᴴ W,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ indep,Matrix.mul_one]
  have hQP : Q*edgeProjector s=edgeProjector s := by
    rw [←hL,←Matrix.mul_assoc,hW]
  have hc := congrArg Matrix.conjTranspose inside
  rw [Matrix.conjTranspose_mul,selfAdjoint] at hc
  have hPQ : Q*edgeProjector s=Q := by
    unfold Q;rw [Matrix.mul_assoc _ Wᴴ _,hc]
  exact hPQ.symm.trans hQP

theorem metric_contraction {s : Spins} (a b : Ix s→ℂ) (W : Matrix (Ix s) J ℂ) (K : Matrix J J ℂ)
    (res : W*K*Wᴴ=edgeProjector s) (fixed : ∀ p,∑ q,b q*edgeProjector s q p=b p) :
    ∑ k,(∑ j,inBasis b W j*K j k)*conj (inBasis a W k)=∑ p,conj (a p)*b p := by
  have hfix : covRow b*edgeProjector s=covRow b := by ext i p;exact fixed p
  have h : ((covRow b*W)*K)*(covRow a*W)ᴴ=covRow b*(covRow a)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc K,←Matrix.mul_assoc W,←Matrix.mul_assoc W K, res,←Matrix.mul_assoc,hfix]
  have H := congrArg (fun M:Matrix Unit Unit ℂ => M () ()) h
  change (∑ k,(∑ j,inBasis b W j*K j k)*star (inBasis a W k))=∑ p,b p*star (a p) at H
  simpa only [Complex.star_def,mul_comm _ (conj (a _))] using H

theorem sew_in_gram_basis (γ : ℝ) (A B : Boundary) (ca cb : ℕ) (matched : localSpins A=localSpins B)
    (W : Matrix (Ix (localSpins A)) J ℂ) (inside : edgeProjector (localSpins A)*W=W)
    (spans : ∃ L : Matrix J (Ix (localSpins A)) ℂ, W*L=edgeProjector (localSpins A))
    (indep : IsUnit (Wᴴ*W).det) :
    sew γ A B ca cb matched=∑ k,(∑ j,inBasis (fun p => readMag (localSpins A) p (jointValue γ B cb)) W j*
      (Wᴴ*W)⁻¹ j k)*conj (inBasis (vertexCovector γ A ca) W k) := by
  have hf (p : Ix (localSpins A)) :
      (∑ q,readMag (localSpins A) q (jointValue γ B cb)*edgeProjector (localSpins A) q p)=
        readMag (localSpins A) p (jointValue γ B cb) := by
    revert p;rw [matched];exact magnetic_projected γ B cb
  rw [metric_contraction _ _ _ _ (gram_resolution W inside spans indep) hf]
  exact sew_is_magnetic_sum ..

#print axioms gram_resolution
#print axioms sew_in_gram_basis
end
end LQG.SpinFoam.Edge
