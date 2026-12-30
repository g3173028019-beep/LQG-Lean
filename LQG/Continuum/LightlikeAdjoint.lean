import LQG.Continuum.LightlikeTwisted
import LQG.Kinematics.ImportedSpinRep

/- Copyright The Lightlike contributors, Apache-2.0; see Lightlike-LICENSE.txt.
Selective port (import paths changed; derivative and exponential-curve sections not needed):
LightLikeProject/lightlike v0.3.0, 943fc92b27b97bf6ec0eee15532bb900c412a3f6
Lightlike/SU2/Su2Exp.lean (6bb11d8499e64437af8eecfa913c3efa4e81a4af) : IsSu2 only.
Lightlike/SpinFoam/TwistedCohomologySU2.lean (2fb4db7e181d46f7cddd35efb50ea40801473e5c) : initial adjoint action.
-/
open Matrix
namespace Lightlike.SU2
/-- `su(2)`: traceless anti-Hermitian `2 × 2` matrices. -/
def IsSu2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop := Xᴴ = -X ∧ X.trace = 0
end Lightlike.SU2

open Matrix Lightlike.SU2

namespace Lightlike.SpinFoam

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `su(2)` as a real subspace of the complex `2 × 2` matrices. -/
def su2 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | IsSu2 X}
  add_mem' {a b} ha hb :=
    ⟨by rw [conjTranspose_add, ha.1, hb.1, neg_add], by rw [trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c X hX :=
    ⟨by rw [conjTranspose_smul, hX.1, smul_neg, star_trivial], by
      rw [trace_smul, hX.2, smul_zero]⟩

lemma mem_su2 {X : Matrix (Fin 2) (Fin 2) ℂ} : X ∈ su2 ↔ IsSu2 X := Iff.rfl

lemma coe_inv_su2 (g : SU2) :
    ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = star (g : Matrix (Fin 2) (Fin 2) ℂ) := rfl

lemma star_mul_su2 (g : SU2) :
    star (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1

lemma isSu2_conj (g : SU2) {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSu2 X) :
    IsSu2 ((g : Matrix (Fin 2) (Fin 2) ℂ) * X * ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [coe_inv_su2]
  refine ⟨?_, ?_⟩
  · rw [← star_eq_conjTranspose, star_mul, star_mul, star_star, ← mul_assoc,
      star_eq_conjTranspose X, hX.1]
    simp [mul_assoc]
  · rw [trace_mul_comm, ← mul_assoc, trace_mul_comm, star_mul_su2, mul_one]
    exact hX.2

/-- The adjoint action of `g ∈ SU(2)` on `su(2)`: `X ↦ g X g⁻¹`. -/
noncomputable def adMap (g : SU2) : su2 →ₗ[ℝ] su2 where
  toFun X := ⟨(g : Matrix (Fin 2) (Fin 2) ℂ) * X * ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ),
    isSu2_conj g X.2⟩
  map_add' X Y := by ext1; simp [mul_add, add_mul]
  map_smul' c X := by ext1; simp

lemma adMap_coe (g : SU2) (X : su2) :
    ((adMap g X : su2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * X * ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- The adjoint representation of `SU(2)` on `su(2)`. -/
noncomputable def adRep : Representation ℝ SU2 su2 where
  toFun := adMap
  map_one' := by
    ext1 X; ext1; simp [adMap_coe]
  map_mul' g h := by
    ext1 X; ext1
    simp [adMap_coe, mul_assoc]

lemma mul_star_su2 (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) * star (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1
lemma adRep_coe (g : SU2) (X : su2) :
    ((adRep g X : su2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * X * star (g : Matrix (Fin 2) (Fin 2) ℂ) := rfl
#print axioms adRep_coe
#print axioms isSu2_conj
end Lightlike.SpinFoam
