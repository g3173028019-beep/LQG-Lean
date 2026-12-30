import LQG.Phenomenology.CubicalGaussFidelity
import LQG.Kinematics.SpinCartesianFlux
import LQG.SpinFoam.RotationCoherence

/-! # Exact Gauss-charge characteristic function of unaveraged loop products
The same Haar-normalized states have a finite-dimensional vertex
rotation representation. Along any Cartesian generator each twice-spin
copy contributes 1−(1−v²)sin²(t/2), where v is the corresponding Bloch
component of that edge's quantization frame. The result is read from
actual unitary SU₂ transformations, not an Abelianized flux assignment.
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinDiff LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.SpinAxis
open LQG.SpinFoam
open LQG.SpinFoam.Edge (ray ray_unit highest)
open Matrix Complex Finset Real
open scoped Topology BigOperators InnerProductSpace
noncomputable section

def axisD (k:Fin 3):Direction:=![direction .x,direction .y,direction .z] k
def about (k:Fin 3) (t:ℝ):SU2:=curve (axisD k) t

theorem about_matrix (k:Fin 3) (t:ℝ):(about k t).val=
  (Real.cos (t/2):ℂ) • (1:Two)+(Complex.I*(Real.sin (t/2):ℂ)) • LightlikePort.pauli k:=by
  ext i j;fin_cases k <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [about,curve,axisD,direction,spinA,spinB,pairMat,LightlikePort.pauli,Matrix.one_apply,
      Complex.mul_re,Complex.mul_im,-Complex.ofReal_cos,-Complex.ofReal_sin,-Complex.ofReal_div]

theorem frame_component (F:SU2) (k:Fin 3):
    (F.valᴴ * LightlikePort.pauli k * F.val) 0 0=(boundaryAxis k (ray F):ℂ):=by
  rw [←pauli_expect]
  simp [axisSpin,act,herm,ray,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]
  ring

theorem framed_rotation (k:Fin 3) (t:ℝ) (F:SU2):
    (F⁻¹*about k t*F).val 0 0=rotationOverlap (boundaryAxis k (ray F)) t:=by
  have hF:F.valᴴ*F.val=1:=Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup F.property)
  change (F.valᴴ*(about k t).val*F.val) 0 0=_
  rw [about_matrix,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_one,hF]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,frame_component,rotationOverlap]

def magReturn (v t:ℝ):ℝ:=1-(1-v^2)*Real.sin (t/2)^2

theorem spectral_weight (n:ℕ) (k:Fin 3) (t:ℝ) (F:SU2):
    overlap n (F⁻¹*about k t*F)=magReturn (boundaryAxis k (ray F)) t ^ n:=by
  unfold overlap;rw [highest,framed_rotation,norm_pow,←pow_mul,Nat.mul_comm,pow_mul]
  congr 1
  let v:=boundaryAxis k (ray F)
  change ‖rotationOverlap v t‖^2=magReturn v t
  rw [←Complex.normSq_eq_norm_sq]
  simp [rotationOverlap,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,magReturn,
    -Complex.ofReal_cos,-Complex.ofReal_sin,-Complex.ofReal_div]
  nlinarith [Real.sin_sq_add_cos_sq (t/2)]

variable {E:Type*} [Fintype E]

theorem magnetic_characteristic (n:E→ℕ) (F:E→SU2) (k:Fin 3) (t:ℝ):
   inner ℂ (embed (magneticProduct n F))
       ((bouquet E).gaugeL2 (fun _=>about k t) (embed (magneticProduct n F)))=
   (haarMass n:ℂ)*((∏e,magReturn (boundaryAxis k (ray (F e))) t ^ (n e):ℝ):ℂ):=by
  rw [(bouquet E).gaugeL2_embed,overlap_full_orbit]
  congr 1;unfold returnProduct;simp_rw [spectral_weight]

theorem summed_axes (F:SU2):(∑k:Fin 3,(1-(boundaryAxis k (ray F))^2))=2:=by
  have h:=pauli_coordinate_norm (ray F)
  rw [ray_unit,one_pow] at h;rw [Fin.sum_univ_three];linarith

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.magnetic_characteristic
