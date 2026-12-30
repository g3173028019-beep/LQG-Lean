import LQG.SpinFoam.PhysicalIntertwiner

/-! Actual two-vertex Lorentzian edge contraction in *any* orthonormal
intertwiner basis. In fact a finite Parseval frame suffices. Ordinary
nonorthonormal coordinates require their inverse Gram; they cannot simply
be inserted into the same diagonal sum. -/
namespace LQG.SpinFoam.Edge
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

variable {J : Type*} [Fintype J]

def covRow {ι : Type*} (a : ι→ℂ) : Matrix Unit ι ℂ := Matrix.of (fun _ p => a p)
def inBasis {s : Spins} (a : Ix s→ℂ) (W : Matrix (Ix s) J ℂ) := fun j => (covRow a*W) () j

theorem parseval_contract {s : Spins} (a b : Ix s→ℂ) (W : Matrix (Ix s) J ℂ)
    (resolution : W*Wᴴ=edgeProjector s) (fixed : ∀ p,∑ q,b q*edgeProjector s q p=b p) :
    ∑ j,conj (inBasis a W j)*inBasis b W j=∑ p,conj (a p)*b p := by
  have hfix : covRow b*edgeProjector s=covRow b := by
    ext i p;exact fixed p
  have h : (covRow b*W)*(covRow a*W)ᴴ=covRow b*(covRow a)ᴴ := by
    rw [Matrix.conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc (covRow b) W _,resolution,hfix]
  have hout := congrArg (fun M:Matrix Unit Unit ℂ => M () ()) h
  change (∑ j,(covRow b*W) () j*star ((covRow a*W) () j))=∑ p,b p*star (a p) at hout
  simpa only [Complex.star_def,mul_comm _ (conj _),inBasis] using hout

theorem sew_basis_independent (γ : ℝ) (A B : Boundary) (ca cb : ℕ) (matched : localSpins A=localSpins B)
    (W : Matrix (Ix (localSpins A)) J ℂ) (res : W*Wᴴ=edgeProjector (localSpins A)) :
    sew γ A B ca cb matched=∑ j,conj (inBasis (vertexCovector γ A ca) W j)*
      inBasis (fun q => readMag (localSpins A) q (jointValue γ B cb)) W j := by
  have hh (p : Ix (localSpins A)) :
      (∑ q,readMag (localSpins A) q (jointValue γ B cb)*edgeProjector (localSpins A) q p)=
        readMag (localSpins A) p (jointValue γ B cb) := by
    revert p;rw [matched];exact magnetic_projected γ B cb
  rw [parseval_contract _ _ _ res hh]
  exact sew_is_magnetic_sum .. 

#print axioms parseval_contract
#print axioms sew_basis_independent
end
end LQG.SpinFoam.Edge
