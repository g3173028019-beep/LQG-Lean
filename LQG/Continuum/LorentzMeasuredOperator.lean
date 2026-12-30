import LQG.Continuum.LorentzFiniteReadout
import LQG.Continuum.HanBoundaryFaceEnvelope
import LQG.SpinFoam.PositiveCartanChamber
/-! Actual compressed corner reconstructed from fixed normalized coherent
CP¹ integrals. A pointwise KAK decomposition identifies its matrix, but
no angular selectors are used to define it or to prove measurability. -/
noncomputable section
open Complex Finset Matrix MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.BoostRadial
open LQG.Kinematics LQG.Kinematics.Graph.Spin LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.Laplace LQG.SpinFoam.Edge
open LQG.SpinFoam.LightlikePort BoostJet
def dress {n:ℕ}(A B:Matrix (MagIx n) (MagIx n) ℂ)(d:MagIx n→ℂ):=
 Bᴴ*diagonal d*A
theorem expand_dressed {n:ℕ}(A B:Matrix (MagIx n) (MagIx n) ℂ)(d x y:MagIx n→ℂ):
 (∑k,d k*((∑i,A k i*x i)*conj (∑j,B k j*y j)))=
 ∑i,∑j,dress A B d j i*(x i*conj (y j)):=by
  have E(k:MagIx n):d k*((∑i,A k i*x i)*conj (∑j,B k j*y j))=
   ∑i,∑j,conj (B k j)*d k*A k i*(x i*conj (y j)):=by
    simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  simp_rw [E];rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm]
  apply sum_congr rfl;intro j _;rw [dress,Matrix.mul_apply,Finset.sum_mul]
  apply sum_congr rfl;intro k _;rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def]
theorem rotate_packet (γ r:ℝ)(n:ℕ)(u v:LQG.Kinematics.Graph.SU2)(t:rotations):
 Magnetic.packet n (diagCoeffs γ r n) ((u⁻¹,v)*t)=
 Magnetic.packet n (fun i:pairIx n=>dress (LQG.Kinematics.Graph.Spin.D n u⁻¹) (LQG.Kinematics.Graph.Spin.D n v)
 (fun k:MagIx n=>magneticTransfer γ r n k) i.2 i.1) t:=by
  rw [diagonal_packet];unfold Magnetic.packet probePair
  simp only [Prod.fst_mul,Prod.snd_mul,Dmul,Matrix.mul_apply,Fintype.sum_prod_type]
  exact expand_dressed _ _ _ (fun i=>LQG.Kinematics.Graph.Spin.D n t.1 i 0) (fun i=>LQG.Kinematics.Graph.Spin.D n t.2 i 0)
def operator (g:ℝ)(n:ℕ)(G:Frame):Matrix (MagIx n) (MagIx n) ℂ:=fun i j=>
 extract n (j,i) (measuredPacket (rhoHan g n/n) n G)
theorem entry_meas (g:ℝ)(n:ℕ)(i j:MagIx n):Measurable (fun G:Frame=>operator g n G i j):=readout_meas _ _ _
theorem actual_dress (g:ℝ)(n:ℕ)(G:Frame)(u v:LQG.Kinematics.Graph.SU2)(r:ℝ)
 (K:G=embed u*cartanFrame (2*r)*embed v):
 operator g n G=dress (LQG.Kinematics.Graph.Spin.D n u⁻¹) (LQG.Kinematics.Graph.Spin.D n v) (fun k:MagIx n=>magneticTransfer (rhoHan g n/n) r n k):=by
  let γ:=rhoHan g n/n
  have U:coherentPhase γ*(Real.pi:ℂ)≠0:=by
    apply mul_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)
    apply norm_ne_zero_iff.mp;rw [coherentPhase_norm];exact inv_ne_zero Real.pi_ne_zero
  have F(t:rotations):measuredPacket γ n G t=
   Magnetic.packet n (fun i:pairIx n=>dress (LQG.Kinematics.Graph.Spin.D n u⁻¹) (LQG.Kinematics.Graph.Spin.D n v)
    (fun k:MagIx n=>magneticTransfer γ r n k) i.2 i.1) t:=by
    rw [←rotate_packet];unfold measuredPacket
    have M:physicalFace γ n 1 G (ray t.1) (reverseRay (ray t.2))=
      physicalFace γ n (cartanFrame (-r)) (cartanFrame r)
       (ray ((u⁻¹,v)*t).1) (reverseRay (ray ((u⁻¹,v)*t).2)):=by
      unfold physicalFace
      rw [midpoint_integral_exact 1 G u v r (by simpa using K) (ray_unit t.1)
       (reverse_is_unit (ray_unit t.2)) γ n,dual_inv,←ray_mul,←ray_mul];rfl
    rw [M,midpoint_packet];apply (div_eq_iff U).mpr;ring
  ext i j;change extract n (j,i) (measuredPacket γ n G)=_
  rw [funext F,extract_exact]
#print axioms actual_dress
#print axioms entry_meas
end LQG.Continuum.BoostRadial
