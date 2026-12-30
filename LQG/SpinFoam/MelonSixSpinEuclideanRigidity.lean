import LQG.SpinFoam.MelonTraceCayleyCoordinates

namespace LQG.SpinFoam.SixSpinRigidity
open Lean.Grind LQG.SpinFoam.ClosedTransport
variable {K : Type} [Field K]
/-- With B=PᵀδP these are precisely the length derivatives of the three radial and three difference edges of the tetrahedron. -/
theorem six_fixed_lengths (B : TraceMat3 K) (h1 : B.a=0) (h2 : B.e=0) (h3 : B.i=0)
    (h12 : B.a+B.e-B.b-B.d=0) (h13 : B.a+B.i-B.c-B.g=0)
    (h23 : B.e+B.i-B.f-B.h=0) : skew3 B := by
  apply mat3_ext <;> simp only [mat3Transpose,mat3Neg] <;> grind only

theorem shape_rigidity (P V : TraceMat3 K) (hp : mat3Det P≠0)
    (ht : skew3 (mat3Mul (mat3Transpose P) V)) (h2 : (2:K)≠0) :
    ∃ a b c : K, V=mat3Mul (skewFromThree a b c) P := by
  let S := mat3Mul V (mat3Inv P)
  have E : mat3Mul S P=V := by
    dsimp [S]; rw [mat3_mul_assoc,mat3_inv_left P hp,mat3_one_right]
  have G : mat3Mul (mat3Transpose P) (mat3Mul (mat3Transpose S) P)=
      mat3Mul (mat3Transpose P) (mat3Mul (mat3Neg S) P) := by
    calc
      _ = mat3Mul (mat3Transpose V) P := by rw [←mat3_mul_assoc,←mat3_transpose_product,E]
      _ = mat3Transpose (mat3Mul (mat3Transpose P) V) := by rw [mat3_transpose_product,mat3_transpose_involutive]
      _ = mat3Neg (mat3Mul (mat3Transpose P) V) := ht
      _ = _ := by rw [mat3_neg_mul,mat3_mul_neg,E]
  have G' := mat3_left_cancel (mat3Transpose P) _ _ (by rwa [mat3_det_transpose]) G
  have G'' := congrArg (fun A => mat3Mul A (mat3Inv P)) G'
  change mat3Mul (mat3Mul (mat3Transpose S) P) (mat3Inv P)=mat3Mul (mat3Mul (mat3Neg S) P) (mat3Inv P) at G''
  simp only [mat3_mul_assoc,mat3_inv_right P hp,mat3_one_right] at G''
  have T := skew_three_coordinates S G'' h2
  exact ⟨S.b,S.c,S.f,E.symm.trans (congrArg (fun A => mat3Mul A P) T)⟩
#print axioms six_fixed_lengths
#print axioms shape_rigidity
end LQG.SpinFoam.SixSpinRigidity
