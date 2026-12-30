import LQG.Canonical.CoframeVariation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! # Nondegeneracy of the E-coordinate change
Every tangent U to a nondegenerate flux triad occurs as the actual first variation
of E=cof(e). This is essential before inferring a Hamiltonian vector field in
E coordinates merely from variations of a coframe. Also checks that the induced
metric meets the upstream ADM theorem's strict positive-definiteness condition.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

theorem metricMat_posDef (p : FiberForm) (hn : fiberDet p ≠ 0) : (metricMat p).PosDef := by
  have h : (metricMat p).PosSemidef := by
    simpa [metricMat, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (frameRows p)
  exact h.posDef_iff_det_ne_zero.mpr (by rw [det_metricMat]; exact pow_ne_zero _ hn)

def cofactorTangent (B : M3) : M3 := B.trace • (1:M3)-B.transpose
def inverseCofactorTangent (C : M3) : M3 := (C.trace/2) • (1:M3)-C.transpose

theorem fluxTangent_rightInverse (C : M3) :
    cofactorTangent (inverseCofactorTangent C)=C := by
  have ht : (inverseCofactorTangent C).trace=C.trace/2 := by
    simp [inverseCofactorTangent, Matrix.trace_sub,Matrix.trace_smul]; ring
  rw [cofactorTangent,ht]
  simp [inverseCofactorTangent, Matrix.transpose_sub]

theorem fluxTangent_leftInverse (B : M3) :
    inverseCofactorTangent (cofactorTangent B)=B := by
  have ht : (cofactorTangent B).trace=2*B.trace := by
    simp [cofactorTangent,Matrix.trace_sub,Matrix.trace_smul]; ring
  rw [inverseCofactorTangent,ht]
  simp [cofactorTangent,Matrix.transpose_sub]

theorem cof_deform_matrix (p : FiberForm) (B : M3) :
    cofVar p (deform B p) = deform (cofactorTangent B) (fiberFlux p) := by
  funext a
  rw [cof_deform]
  simp only [deform,cofactorTangent,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.transpose_apply,smul_eq_mul,sub_smul,Finset.sum_sub_distrib]
  simp

def liftFluxVariation (p U : FiberForm) : FiberForm :=
  deform (inverseCofactorTangent (tangentMatrix (fiberFlux p) U)) p

theorem cof_flux_lift (p U : FiberForm) (hn : fiberDet p ≠ 0) :
    cofVar p (liftFluxVariation p U) = U := by
  unfold liftFluxVariation
  rw [cof_deform_matrix,fluxTangent_rightInverse,deform_spans]
  rw [det_cofactor]; exact pow_ne_zero _ hn

theorem every_flux_variation (p U : FiberForm) (hn : fiberDet p ≠ 0) (a j : Coord) :
    HasDerivAt (fun t => fiberFlux (perturbRows p (liftFluxVariation p U) t) a j) (U a j) 0 := by
  convert cof_derivative p (liftFluxVariation p U) a j using 1
  rw [cof_flux_lift p U hn]

#print axioms metricMat_posDef
#print axioms every_flux_variation
end
end LQG.Canonical
