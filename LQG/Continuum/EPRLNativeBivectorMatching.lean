import LQG.Continuum.EPRLNativeMixedTangents
import LQG.SpinFoam.FaceNormalPair

/-! Actual transported coherent bivectors in the original common
SL(2,C) frame. The normalized Bloch matrix is already the original
Pauli normal readout, via FaceNormalPair.read_bloch. Retain its true
two oriented endpoints and the actual common CP1 coordinate. -/
namespace LQG.Continuum.EPRLNativeBivectorMatching
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open Complex Matrix
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 250000

def crossMatrix (a b : Spinor) : Mat2 :=
  !![a.1*conj b.1,a.1*conj b.2;a.2*conj b.1,a.2*conj b.2]

theorem cross_scale_left (c : ℂ) (a b : Spinor) :
    crossMatrix (scale c a) b=c • crossMatrix a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix,scale,Matrix.smul_apply] <;> ring

theorem cross_sub_left (a b z : Spinor) :
    crossMatrix (a-b) z=crossMatrix a z-crossMatrix b z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix,Matrix.sub_apply] <;> ring

theorem cross_left_action (M : Mat2) (a b : Spinor) :
    M*crossMatrix a b=crossMatrix (act M a) b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix,act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- Exact original CP1 transport of the normalized coherent rank-one
density; its right covector uses the common untransported ray. -/
theorem ray_transport_factor (X : Frame) (z : Spinor) :
    rayMatrix (transport X z)=crossMatrix (transport X z) z * X.val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rayMatrix,crossMatrix,transport,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem conjugate_ray_transport (X : Frame) (z : Spinor) :
    conjugate X (rayMatrix (transport X z)) =
      crossMatrix (act X.val (transport X z)) z := by
  have hcancel : X.val*X⁻¹.val=(1:Mat2) := by
    change (X*X⁻¹).val=_
    simp
  rw [conjugate,ray_transport_factor]
  simp only [Matrix.mul_assoc,hcancel,Matrix.mul_one]
  exact cross_left_action _ _ _

lemma conjugate_smul_native (X : Frame) (c : ℂ) (M : Mat2) :
    conjugate X (c • M)=c • conjugate X M := by
  simp only [conjugate,Matrix.mul_smul,Matrix.smul_mul]
lemma conjugate_one_native (X : Frame) : conjugate X (1:Mat2)=1 := by
  unfold conjugate
  rw [Matrix.mul_one]
  change (X*X⁻¹).val=_
  simp

/-- A true aligned coherent spinor in the original frame has its
transported Pauli normal determined by the actual normalized dual
column and the actual common projective ray. No orientation/direction
matching is assumed in this identity. -/
theorem actual_aligned_bloch_transport (X : Frame) (z xi : Spinor)
    (hu:sizeSq xi=1) (halign:∃ a:ℂ,xi=scale a (transport X z)) :
    conjugate X (blochMatrix xi)=
      (2:ℂ) • crossMatrix (dualSpinor X z) z-1 := by
  rw [bloch_aligned hu halign,blochMatrix,conjugate_sub,conjugate_smul_native,
    conjugate_one_native,conjugate_ray_transport]
  unfold dualSpinor
  rw [cross_scale_left,smul_smul]
  congr 2
  simp only [Complex.ofReal_inv]
  ring

/-- Real Lorentz-algebra representation of the actual oriented
spin-weighted simple coherent bivector: the Pauli normal is a compact
rotation generator i n·σ, transported by the actual SL2C frame. -/
def actualTransportedBivector (j : ℝ) (X : Frame) (xi : Spinor) : Mat2 :=
  (Complex.I*(j:ℂ)) • conjugate X (blochMatrix xi)

/-- At an actual original saturated EPRL wedge the two outward
transported bivectors' sum is exactly the dual-column difference
paired with the common ray. The opposite endpoint uses the original
antipodal spinor, not an imposed final matching condition. -/
theorem actual_aligned_bivector_gap (j : ℝ) (X Y : Frame) (z xi eta : Spinor)
    (hz:z≠(0,0)) (hu:sizeSq xi=1) (hv:sizeSq eta=1)
    (sat:lorentzRatio X Y z xi eta=1) :
    actualTransportedBivector j X xi+actualTransportedBivector j Y eta =
      (2*Complex.I*(j:ℂ)) • crossMatrix (dualSpinor X z-dualSpinor Y z) z := by
  obtain ⟨ha,hb⟩ := (saturated_iff_aligned X Y hz hu hv).mp sat
  have hX := actual_aligned_bloch_transport X z xi hu ha
  have hY := actual_aligned_bloch_transport Y z (antipode eta) ((sizeSq_antipode _).trans hv) hb
  have hY' : conjugate Y (blochMatrix eta)=
      -((2:ℂ) • crossMatrix (dualSpinor Y z) z-1) := by
    rw [blochMatrix_antipode (unit_nonzero hv)] at hY
    simp only [conjugate,Matrix.mul_neg,Matrix.neg_mul] at hY ⊢
    simpa only [neg_neg] using congrArg Neg.neg hY
  rw [actualTransportedBivector,actualTransportedBivector,hX,hY',cross_sub_left]
  ext a b
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul]
  ring

#print axioms ray_transport_factor
#print axioms actual_aligned_bloch_transport
#print axioms actual_aligned_bivector_gap
end
end LQG.Continuum.EPRLNativeBivectorMatching
