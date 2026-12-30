import LQG.Geometry.HighValencePhysicalDecomposition
import LQG.Kinematics.PhysicalSpinCasimir

namespace LQG.Geometry.HighValenceCasimir
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.SpinDiff (direction spin_rotation_derivative casimir_from_rotations casimir)
open LQG.Kinematics.Graph.SpinAxis (curve)
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.SpinParity (index localSpin)
open LQG.Geometry.VertexGaugeFlow (net net_tangent axisFlux axis_decompose total)
open LQG.Geometry.GeneralGraspCasimir (cas dot)
open LQG.Geometry.HighValenceChannelFrame (mult)
open LQG.Geometry.HighValenceChannelCount (AllLabel)
open LQG.Geometry.HighValenceSchurChannels (channel channel_intertwines)
open LQG.Geometry.HighValencePhysicalDecomposition
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem total_tangent (n:ι→ℕ) (a:Axis) (p q:SpinBasis n) :
    HasDerivAt (fun t=>net n (curve (direction (index a)) t) p q) ((Complex.I •total n a) p q) 0 := by
  have h : axisFlux n (direction (index a))=Complex.I •total n a := by
    cases a <;> simp [axis_decompose,direction,index]
  simpa only [h] using net_tangent n (direction (index a)) p q

theorem channel_flux (n:ι→ℕ) (c:ℕ) (k:mult n c) (a:Axis) : total n a*channel n c k=channel n c k*localSpin c a := by
  let W:=channel n c k
  ext p j
  have hL : HasDerivAt (fun t=>(net n (curve (direction (index a)) t)*W) p j) (((Complex.I •total n a)*W) p j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum (fun q _=>(total_tangent n a p q).mul_const (W q j))
  have hR : HasDerivAt (fun t=>(W*D c (curve (direction (index a)) t)) p j) ((W*(Complex.I •localSpin c a)) p j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum (fun q _=>(spin_rotation_derivative c (index a) q j).const_mul (W p q))
  have he : (fun t=>(net n (curve (direction (index a)) t)*W) p j)=fun t=>(W*D c (curve (direction (index a)) t)) p j := by
    funext t
    exact congrFun (congrFun (channel_intertwines n c k (curve (direction (index a)) t)) p) j
  rw [he] at hL
  have hh:=hL.unique hR
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at hh
  exact mul_left_cancel₀ Complex.I_ne_zero hh

def totalCas (n:ι→ℕ) : Mat (SpinBasis n) := cas (total n)
def casValue (c:ℕ) : ℂ := ((c:ℂ)/2)*((c:ℂ)/2+1)

theorem channel_casimir (n:ι→ℕ) (c:ℕ) (k:mult n c) : totalCas n*channel n c k=casValue c •channel n c k := by
  let W:=channel n c k
  have h (a:Axis) : total n a*total n a*W=W*(localSpin c a*localSpin c a) := by rw [Matrix.mul_assoc,channel_flux n c k a,←Matrix.mul_assoc,channel_flux n c k a,Matrix.mul_assoc]
  unfold totalCas cas dot
  rw [Matrix.add_mul,Matrix.add_mul,h,h,h,←Matrix.mul_add,←Matrix.mul_add]
  change W*casimir c=_
  rw [casimir_from_rotations,Matrix.mul_smul,Matrix.mul_one]
  rfl

def coupledCas (n:ι→ℕ) : Mat (AllLabel n) := diagonal (fun q=>casValue (q.1:ℕ))

theorem cas_intertwines (n:ι→ℕ) : totalCas n*coupling n=coupling n*coupledCas n := by
  ext p q
  rcases q with ⟨c,⟨k,j⟩⟩
  rw [coupledCas,Matrix.mul_diagonal]
  have h:=congrArg (fun A:Matrix (SpinBasis n) (Fin (c.val+1)) ℂ=>A p j) (channel_casimir n c k)
  change (totalCas n*channel n c k) p j=casValue c*channel n c k p j at h
  change (totalCas n*channel n c k) p j=channel n c k p j*casValue c
  exact h.trans (mul_comm _ _)

theorem actual_casimir_diagonalization (n:ι→ℕ) : totalCas n=coupling n*coupledCas n*(coupling n)ᴴ := by rw [←cas_intertwines,Matrix.mul_assoc,coupling_right,Matrix.mul_one]

#print axioms channel_flux
#print axioms channel_casimir
#print axioms actual_casimir_diagonalization
end
end LQG.Geometry.HighValenceCasimir
