import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace LQG.Geometry.FluxTetrahedron
noncomputable section
open Matrix
abbrev V := Fin 3 → ℝ
def face (u v : V) : V := (1/2 : ℝ) • (u ⨯₃ v)
def jac (u v w : V) : ℝ := u ⬝ᵥ (v ⨯₃ w)

theorem oriented_boundary (u v w : V) : face (v-u) (w-u) = face v w + face w u + face u v := by
  funext i
  fin_cases i <;> simp [face,cross_apply,Pi.smul_apply] <;> ring

theorem cofactor_reconstruction (u v w : V) : (face w u) ⨯₃ (face u v) = (jac u v w/4) • u := by
  funext i
  fin_cases i <;> simp [face,jac,cross_apply,vec3_dotProduct,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem recover_edge (u v w : V) (h : jac u v w ≠ 0) : (4 / jac u v w) • ((face w u) ⨯₃ (face u v)) = u := by
  rw [cofactor_reconstruction,smul_smul]
  have he : (4/jac u v w)*(jac u v w/4)=1 := by field_simp
  rw [he,one_smul]

theorem triple_flux (u v w : V) : (face v w) ⬝ᵥ ((face w u) ⨯₃ (face u v)) = (jac u v w)^2/8 := by
  rw [cofactor_reconstruction]
  unfold face
  rw [dotProduct_smul,smul_dotProduct,dotProduct_comm (v ⨯₃ w) u]
  simp only [smul_eq_mul,jac]
  ring

theorem volume_from_faces (u v w : V) : (|jac u v w|/6)^2 = (2/9)*|(face v w) ⬝ᵥ ((face w u) ⨯₃ (face u v))| := by
  rw [triple_flux, abs_of_nonneg (by positivity : 0 ≤ (jac u v w)^2/8),div_pow,sq_abs]
  ring

def A : V := ![1,0,0]
def B : V := ![0,1,0]
def A' : V := ![2,0,0]
def B' : V := ![0,1/2,0]

theorem flux_does_not_match_shape : face A B = face A' B' ∧ A ⬝ᵥ A = 1 ∧ A' ⬝ᵥ A' ≠ 1 ∧ B' ⬝ᵥ B' ≠ 1 ∧ (A'-B') ⬝ᵥ (A'-B') ≠ 1 := by
  constructor
  · funext i; fin_cases i <;> norm_num [A,B,A',B',face,cross_apply,Pi.smul_apply]
  · norm_num [A,B,A',B',vec3_dotProduct]

#print axioms oriented_boundary
#print axioms cofactor_reconstruction
#print axioms recover_edge
#print axioms triple_flux
#print axioms volume_from_faces
#print axioms flux_does_not_match_shape
end
end LQG.Geometry.FluxTetrahedron
