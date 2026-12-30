import LQG.Geometry.HighValenceHomSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Vec

namespace LQG.Geometry.HighValenceChannelFrame
noncomputable section
open Matrix Complex
open scoped InnerProductSpace
open LQG.Geometry.ActualAL
open LQG.Geometry.HighValenceHomSpace
open LQG.Geometry.HighValenceFusionPaths
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def vecLin (n:ι→ℕ) (c:ℕ) : Matrix (SpinBasis n) (Fin (c+1)) ℂ ≃ₗ[ℂ] (Fin (c+1)×SpinBasis n→ℂ) where
  toFun := Matrix.vec
  invFun f:=fun p j=>f (j,p)
  left_inv A:=rfl
  right_inv f:=by funext p;rcases p with ⟨i,j⟩;rfl
  map_add' A B:=rfl
  map_smul' z A:=rfl

def vecHilbert (n:ι→ℕ) (c:ℕ) : Matrix (SpinBasis n) (Fin (c+1)) ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (c+1)×SpinBasis n) :=
  (vecLin n c).trans (EuclideanSpace.equiv (Fin (c+1)×SpinBasis n) ℂ).symm.toLinearEquiv

def hilbertHom (n:ι→ℕ) (c:ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin (c+1)×SpinBasis n)) := (homSpace n c).map (vecHilbert n c).toLinearMap

def hilbertEquiv (n:ι→ℕ) (c:ℕ) : homSpace n c ≃ₗ[ℂ] hilbertHom n c :=
  Submodule.equivMapOfInjective (vecHilbert n c).toLinearMap (vecHilbert n c).injective (homSpace n c)

theorem hilbert_rank (n:ι→ℕ) (c:ℕ) : Module.finrank ℂ (hilbertHom n c)=(paths (labels n)).count c := by rw [←(hilbertEquiv n c).finrank_eq,hom_rank]

abbrev mult (n:ι→ℕ) (c:ℕ) := Fin ((paths (labels n)).count c)

def frame (n:ι→ℕ) (c:ℕ) : OrthonormalBasis (mult n c) ℂ (hilbertHom n c) := (stdOrthonormalBasis ℂ (hilbertHom n c)).reindex (finCongr (hilbert_rank n c))

def rawHom (n:ι→ℕ) (c:ℕ) (k:mult n c) : homSpace n c := (hilbertEquiv n c).symm (frame n c k)
def rawMat (n:ι→ℕ) (c:ℕ) (k:mult n c) : Matrix (SpinBasis n) (Fin (c+1)) ℂ := (rawHom n c k).val

theorem raw_toHilbert (n:ι→ℕ) (c:ℕ) (k:mult n c) : vecHilbert n c (rawMat n c k)=(frame n c k).val := by
  have h:hilbertEquiv n c (rawHom n c k)=frame n c k := (hilbertEquiv n c).apply_symm_apply _
  exact congrArg Subtype.val h

theorem vecHilbert_inner (n:ι→ℕ) (c:ℕ) (A B:Matrix (SpinBasis n) (Fin (c+1)) ℂ) :
    inner ℂ (vecHilbert n c A) (vecHilbert n c B)=(Aᴴ*B).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  exact star_vec_dotProduct_vec A B

theorem raw_trace_orthogonal (n:ι→ℕ) (c:ℕ) (k l:mult n c) : ((rawMat n c k)ᴴ*rawMat n c l).trace=if k=l then 1 else 0 := by
  rw [←vecHilbert_inner n c,raw_toHilbert,raw_toHilbert]
  change inner ℂ (frame n c k) (frame n c l)=_
  exact (orthonormal_iff_ite.mp (frame n c).orthonormal) k l

#print axioms hilbert_rank
#print axioms vecHilbert_inner
#print axioms raw_trace_orthogonal
end
end LQG.Geometry.HighValenceChannelFrame
