import LQG.SpinFoam.PolarizationSchur
import LQG.SpinFoam.RadiativeTransferNorm
import LQG.SpinFoam.FixedFrameSelection

/-! Two measured, independent coherent endpoint rotations produce the
true norm-square single-face response. Not a positive replacement for
a multi-face vertex integrand: the common tetrahedral rotations there
are correlated, and noncompact frame integrations still need control. -/
namespace LQG.SpinFoam.Magnetic
open Complex Matrix Finset MeasureTheory Filter LQG.Kinematics
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin Edge Laplace
open scoped ComplexConjugate Topology
noncomputable section

def diagCoeffs (γ r:ℝ)(n:ℕ)(i:pairIx n):ℂ:=
  if i.1=i.2 then magneticTransfer γ r n i.1 else 0

theorem diagonal_packet (γ r:ℝ)(n:ℕ)(g:rotations):
  packet n (diagCoeffs γ r n) g=
    ∑i:MagIx n,magneticTransfer γ r n i*(D n g.1 i 0*conj (D n g.2 i 0)):=by
  simp [packet,Fintype.sum_prod_type,diagCoeffs,probePair,ite_mul]

theorem diagonal_energy (γ r:ℝ)(n:ℕ):
    (∑i:pairIx n,‖diagCoeffs γ r n i‖^2)=∑k∈range (n+1),‖magneticTransfer γ r n k‖^2:=by
  rw [←Fin.sum_univ_eq_sum_range (fun k=>‖magneticTransfer γ r n k‖^2)]
  simp [Fintype.sum_prod_type,diagCoeffs,apply_ite]

def polarizationPower (γ:ℝ)(n:ℕ)(X Y:Frame)(g:rotations):ℝ:=
  ‖physicalFace γ n X Y (ray g.1) (reverseRay (ray g.2))‖^2

theorem midpoint_packet (γ r:ℝ)(n:ℕ)(g:rotations):
    physicalFace γ n (cartanFrame (-r)) (cartanFrame r) (ray g.1) (reverseRay (ray g.2))=
       (coherentPhase γ*(Real.pi:ℂ))*packet n (diagCoeffs γ r n) g:=by
  rw [physicalFace,mul_assoc,matrix_generates,dual_inv,diagonal_packet,←mul_assoc]
  congr 1
  simp only [boostMatrix,Matrix.mulVec_diagonal,←highest_column]
  apply sum_congr rfl;intro i _;ring

theorem midpoint_power (γ r:ℝ)(n:ℕ):
  ((n:ℝ)+1)^2*(∫g,polarizationPower γ n (cartanFrame (-r)) (cartanFrame r) g ∂rotationMeasure)=
    ∑k∈range (n+1),‖magneticTransfer γ r n k‖^2:=by
  simp only [polarizationPower,midpoint_packet,norm_mul,coherentPhase_norm,norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,inv_mul_cancel₀ Real.pi_ne_zero,one_mul]
  rw [packet_hs,diagonal_energy]

theorem angular_return (γ:ℝ)(n:ℕ)(X Y:Frame)(u v:SU2)(r:ℝ)(h:X⁻¹*Y=embed u*cartanFrame (2*r)*embed v):
  ((n:ℝ)+1)^2*(∫g,polarizationPower γ n X Y g ∂rotationMeasure)=
    ∑k∈range (n+1),‖magneticTransfer γ r n k‖^2:=by
  have trans(g:rotations):polarizationPower γ n X Y g=
       polarizationPower γ n (cartanFrame (-r)) (cartanFrame r) ((u⁻¹,v)*g):=by
    unfold polarizationPower physicalFace
    rw [midpoint_integral_exact X Y u v r h (ray_unit g.1) (reverse_is_unit (ray_unit g.2)) γ n,
      dual_inv,←ray_mul,←ray_mul];rfl
  simp_rw [trans]
  rw [integral_mul_left_eq_self]
  exact midpoint_power γ r n

theorem physical_large_spin_response (γ:ℝ)(X Y:Frame)(u v:SU2)(r:ℝ)
   (h:X⁻¹*Y=embed u*cartanFrame (2*r)*embed v)(hr:0 < separation r):
   Tendsto (fun n:ℕ=>((n:ℝ)+1)^2*∫g,polarizationPower γ n X Y g ∂rotationMeasure) atTop
     (𝓝 (2/((1+γ^2)*Real.sinh (2*r)^2))):=by
   simpa only [angular_return γ _ X Y u v r h] using hs_limit γ r hr
#print axioms angular_return
#print axioms physical_large_spin_response
end
end LQG.SpinFoam.Magnetic
