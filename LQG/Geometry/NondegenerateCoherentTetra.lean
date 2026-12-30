import LQG.Geometry.CoherentPairProbe
import LQG.Geometry.FluxTetrahedron
import LQG.SpinFoam.RotationCoherence
import LQG.SpinFoam.GeometricFace

namespace LQG.Geometry.NondegenerateCoherentTetra
noncomputable section
open Matrix Finset Complex
open scoped ComplexConjugate
open LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Edge
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.CoherentPairProbe
open LQG.Geometry.FluxTetrahedron

def raw : Fin 4→Spinor := ![(2,1+Complex.I),(1,1-Complex.I),(1,-1+Complex.I),(2,-1-Complex.I)]

theorem raw_nonzero (i:Fin 4) : raw i≠(0,0) := by
  intro h
  have h1:=congrArg Prod.fst h
  fin_cases i <;> norm_num [raw] at h1

def rays (i:Fin 4) : Spinor := unitRay (raw i)
def dirs (i:Fin 4) : SU2 := lift (rays i) (unitRay_norm (raw_nonzero i))

theorem ray_exact (i:Fin 4) : ray (dirs i)=rays i := ray_lift _ _

theorem axis_scale (t:ℂ) (k:Fin 3) (z:Spinor) : boundaryAxis k (scale t z)=normSq t*boundaryAxis k z := by
  unfold boundaryAxis axisSpin
  rw [act_scale,herm_scale_left,herm_scale_right,←mul_assoc,←normSq_eq_conj_mul_self]
  simp [Complex.mul_re]

theorem axis_unit (k:Fin 3) (z:Spinor) : boundaryAxis k (unitRay z)=boundaryAxis k z/sizeSq z := by
  rw [unitRay,axis_scale,normSq_ofReal,←sq,inv_pow,Real.sq_sqrt (sizeSq_nonneg _)]
  ring

def normal (i:Fin 4) : V := fun k=>boundaryAxis k (ray (dirs i))
def expected : Fin 4→V := ![![2/3,2/3,1/3],![2/3,-2/3,-1/3],![-2/3,2/3,-1/3],![-2/3,-2/3,1/3]]

theorem normal_exact (i:Fin 4) : normal i=expected i := by
  funext k
  simp only [normal,ray_exact,rays,axis_unit]
  fin_cases i <;> fin_cases k <;>
    norm_num [raw,expected,sizeSq,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,act,herm,
      normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem closure : ∑ i:Fin 4,normal i=0 := by
  funext k
  rw [Fin.sum_univ_four]
  simp only [normal_exact,Pi.add_apply,Pi.zero_apply]
  fin_cases k <;> norm_num [expected]

theorem gram_exact (i j:Fin 4) : normal i ⬝ᵥ normal j=
    if i=j then 1 else if (i.val+j.val=3) then -7/9 else -1/9 := by
  rw [normal_exact,normal_exact]
  fin_cases i <;> fin_cases j <;> norm_num [expected,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]

theorem normal_triple : jac (normal 0) (normal 1) (normal 2)=16/27 := by
  simp only [normal_exact]
  norm_num [expected,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]

theorem scale_det (a b:ℂ) (x y:Spinor) : areaDet (scale a x) (scale b y)=a*b*areaDet x y := by
  unfold areaDet scale
  ring

theorem nonzero_unit_det {x y:Spinor} (hx:x≠(0,0)) (hy:y≠(0,0)) (h:areaDet x y≠0) :
    areaDet (unitRay x) (unitRay y)≠0 := by
  have ha : (↑((Real.sqrt (sizeSq x))⁻¹:ℝ):ℂ)≠0 := by exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 (sizeSq_pos hx)).ne'
  have hb : (↑((Real.sqrt (sizeSq y))⁻¹:ℝ):ℂ)≠0 := by exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 (sizeSq_pos hy)).ne'
  unfold unitRay
  rw [scale_det]
  exact mul_ne_zero (mul_ne_zero ha hb) h

theorem raw_det01 : areaDet (raw 0) (raw 1)=1-3*Complex.I := by norm_num [raw,areaDet] <;> ring
theorem raw_det23 : areaDet (raw 2) (raw 3)=1-3*Complex.I := by norm_num [raw,areaDet] <;> ring

theorem det_value_nonzero : (1-3*Complex.I:ℂ)≠0 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [Complex.mul_re] at h'

theorem dirs_det01 : areaDet (ray (dirs 0)) (ray (dirs 1))≠0 := by
  simp only [ray_exact,rays]
  apply nonzero_unit_det (raw_nonzero 0) (raw_nonzero 1)
  rw [raw_det01];exact det_value_nonzero

theorem dirs_det23 : areaDet (ray (dirs 2)) (ray (dirs 3))≠0 := by
  simp only [ray_exact,rays]
  apply nonzero_unit_det (raw_nonzero 2) (raw_nonzero 3)
  rw [raw_det23];exact det_value_nonzero

def flux (n:ℕ) (i:Fin 4) : V := (n/2:ℝ) • normal i

theorem flux_closure (n:ℕ) : ∑ i:Fin 4,flux n i=0 := by
  simp only [flux,←Finset.smul_sum,closure,smul_zero]

theorem flux_triple (n:ℕ) : jac (flux n 0) (flux n 1) (flux n 2)=(n/2:ℝ)^3*(16/27) := by
  simp [flux,normal_exact,expected,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply]
  ring

theorem nondegenerate_physical_packet (n:ℕ) (hn:0<n) :
    (∑ i:Fin 4,flux n i=0) ∧ 0<jac (flux n 0) (flux n 1) (flux n 2) ∧
    packet (pairedSpins n n) dirs≠0 ∧ ∀g:SU2,action (pairedSpins n n) g*ᵥpacket (pairedSpins n n) dirs=packet (pairedSpins n n) dirs := by
  refine ⟨flux_closure n,?_,nonzero_of_det n n dirs dirs_det01 dirs_det23,packet_invariant _ _⟩
  rw [flux_triple]
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  positivity

#print axioms normal_exact
#print axioms gram_exact
#print axioms flux_triple
#print axioms nondegenerate_physical_packet
end
end LQG.Geometry.NondegenerateCoherentTetra
