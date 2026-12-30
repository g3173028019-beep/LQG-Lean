import LQG.SpinFoam.MelonRelativeCharacterChart

/-! Two-sided local coordinate inverse for the residual orthogonal
Pauli frame. The inverse Cayley map is exactly the original skew
matrix, and the base selected orthogonal factor has no singular
Cayley denominator (det(2I)≠0). The generic character chart therefore
has nine genuine algebraic coordinates, not just a surjective
family of trace representatives. Differential smoothness of the
chosen complex square root branches remains the analytic step. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

theorem cayley_plus_explicit (A : TraceMat3 K) (hU:mat3Det (minusFrame A)≠0) :
    plusFrame (cayley3 A)=mat3Scale 2 (mat3Inv (minusFrame A)) := by
  let U:=minusFrame A
  let V:=plusFrame A
  have H:mat3Add U V=mat3Scale 2 mat3One := by
    unfold U V minusFrame plusFrame
    apply mat3_ext <;> simp only [mat3Add,mat3Sub,mat3Neg,mat3Scale,mat3One] <;> grind
  change mat3Add mat3One (mat3Mul V (mat3Inv U))=mat3Scale 2 (mat3Inv U)
  calc
    _=mat3Add (mat3Mul U (mat3Inv U)) (mat3Mul V (mat3Inv U)) := by rw [mat3_inv_right U hU]
    _=mat3Mul (mat3Add U V) (mat3Inv U) := (mat3_add_mul ..).symm
    _=_ := by rw [H,mat3_scale_mul,mat3_one_left]

theorem cayley_minus_explicit (A : TraceMat3 K) (hU:mat3Det (minusFrame A)≠0) :
    fromMinusOne (cayley3 A)=mat3Scale 2 (mat3Mul A (mat3Inv (minusFrame A))) := by
  let U:=minusFrame A
  let V:=plusFrame A
  have H:mat3Sub V U=mat3Scale 2 A := by
    unfold U V minusFrame plusFrame
    apply mat3_ext <;> simp only [mat3Add,mat3Sub,mat3Neg,mat3Scale,mat3One] <;> grind
  change mat3Sub (mat3Mul V (mat3Inv U)) mat3One=mat3Scale 2 (mat3Mul A (mat3Inv U))
  calc
    _=mat3Sub (mat3Mul V (mat3Inv U)) (mat3Mul U (mat3Inv U)) := by rw [mat3_inv_right U hU]
    _=mat3Mul (mat3Sub V U) (mat3Inv U) := (mat3_sub_mul ..).symm
    _=_ := by rw [H,mat3_scale_mul]

theorem cayley_two_sided_inverse (A : TraceMat3 K) (hU:mat3Det (minusFrame A)≠0)
    (h2:(2:K)≠0) :
    mat3Det (plusFrame (cayley3 A))≠0 ∧ inverseCayley3 (cayley3 A)=A := by
  have hW : mat3Det (plusFrame (cayley3 A))≠0 := by
    rw [cayley_plus_explicit A hU,mat3_det_scale]
    have H:=mat3_inverse_det_nonzero _ hU
    intro E
    rcases Field.of_mul_eq_zero E with E|E
    · apply h2
      have P:(2:K)^2*(2:K)=0 := by grind
      rcases Field.of_mul_eq_zero P with P|P
      · have Q:(2:K)*(2:K)=0 := by grind
        exact (Field.of_mul_eq_zero Q).elim id id
      · exact P
    · exact H E
  refine ⟨hW,?_⟩
  have H:mat3Mul A (plusFrame (cayley3 A))=fromMinusOne (cayley3 A) := by
    rw [cayley_plus_explicit A hU,cayley_minus_explicit A hU,mat3_mul_scale]
  unfold inverseCayley3
  rw [←H,mat3_mul_assoc,mat3_inv_right _ hW,mat3_one_right]

theorem cayley_injective_open (A B : TraceMat3 K)
    (hA:mat3Det (minusFrame A)≠0) (hB:mat3Det (minusFrame B)≠0)
    (h2:(2:K)≠0) (h:cayley3 A=cayley3 B) : A=B := by
  have E:=congrArg inverseCayley3 h
  rwa [(cayley_two_sided_inverse A hA h2).2,(cayley_two_sided_inverse B hB h2).2] at E

theorem base_cayley_nonsingular (T O0 : TraceMat3 K) (hT:mat3Det T≠0)
    (hO0:orthogonal3 O0) (h2:(2:K)≠0) :
    mat3Det (plusFrame (mat3Mul (mat3Transpose O0) (mat3Mul (mat3Mul O0 T) (mat3Inv T))))≠0 := by
  rw [mat3_mul_assoc O0 T (mat3Inv T),mat3_inv_right T hT,mat3_one_right,
    show mat3Mul (mat3Transpose O0) O0=mat3One from hO0]
  have E:plusFrame (mat3One:TraceMat3 K)=mat3Scale 2 mat3One := by
    apply mat3_ext <;> simp only [plusFrame,mat3Add,mat3One,mat3Scale] <;> grind
  rw [E,mat3_det_scale,mat3_det_one]
  intro H
  have P:(2:K)^2*2=0 := by grind
  rcases Field.of_mul_eq_zero P with P|P
  · have Q:(2:K)*(2:K)=0 := by grind
    exact h2 ((Field.of_mul_eq_zero Q).elim id id)
  · exact h2 P

theorem local_relative_frame_unique
    (T O0 : TraceMat3 K) (hT:mat3Det T≠0) (hO0:orthogonal3 O0) (h2:(2:K)≠0)
    (a b c a' b' c' : K)
    (ha:mat3Det (minusFrame (skewFromThree a b c))≠0)
    (hb:mat3Det (minusFrame (skewFromThree a' b' c'))≠0)
    (H:mat3Mul (mat3Mul O0 (cayley3 (skewFromThree a b c))) T=
      mat3Mul (mat3Mul O0 (cayley3 (skewFromThree a' b' c'))) T) :
    a=a' ∧ b=b' ∧ c=c' := by
  have E:=congrArg (fun X=>mat3Mul X (mat3Inv T)) H
  simp only [mat3_mul_assoc,mat3_inv_right T hT,mat3_one_right] at E
  have F:=mat3_left_cancel O0 _ _ (orthogonal_det_nonzero O0 hO0) E
  have G:=cayley_injective_open _ _ ha hb h2 F
  exact ⟨congrArg TraceMat3.b G,congrArg TraceMat3.c G,congrArg TraceMat3.f G⟩

#print axioms cayley_two_sided_inverse
#print axioms cayley_injective_open
#print axioms base_cayley_nonsingular
#print axioms local_relative_frame_unique
end LQG.SpinFoam.ClosedTransport
