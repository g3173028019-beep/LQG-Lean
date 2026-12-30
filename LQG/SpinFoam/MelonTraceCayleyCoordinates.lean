import LQG.SpinFoam.MelonTraceFrameMat3

/-! Local three-parameter Cayley chart on the residual orthogonal
Pauli frame. Near any nonsingular relative character base, the
orthogonal factor differs from its base value by a matrix W near
identity; W+I is invertible there. Cayley inverse is a genuine
skew 3×3 matrix and forward/inverse are exact. Together with six
trace invariants this supplies the missing 3 complex spectator
coordinates of three normalized SL₂ nodes. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

theorem mat3_det_product (A B : TraceMat3 K) :
    mat3Det (mat3Mul A B)=mat3Det A*mat3Det B := by
  simp only [mat3Det,mat3Mul]
  grind

theorem mat3_det_scale (p:K) (A:TraceMat3 K) :
    mat3Det (mat3Scale p A)=p^3*mat3Det A := by
  simp only [mat3Det,mat3Scale]
  grind

theorem mat3_det_one : mat3Det (mat3One:TraceMat3 K)=1 := by
  simp only [mat3Det,mat3One];grind

theorem mat3_inverse_det_nonzero (A : TraceMat3 K) (h:mat3Det A≠0) :
    mat3Det (mat3Inv A)≠0 := by
  have H:=congrArg mat3Det (mat3_inv_left A h)
  rw [mat3_det_product,mat3_det_one] at H
  intro E;rw [E] at H
  exact Field.zero_ne_one (α:=K) (by grind)

theorem orthogonal_det_nonzero (W : TraceMat3 K) (h:orthogonal3 W) :
    mat3Det W≠0 := by
  have H:=congrArg mat3Det h
  unfold mat3Gram at H
  rw [mat3_det_product,mat3_det_transpose,mat3_det_one] at H
  intro E
  rw [E] at H
  exact Field.zero_ne_one (α:=K) (by grind)

theorem orthogonal_right_inverse (W : TraceMat3 K) (h:orthogonal3 W) :
    mat3Mul W (mat3Transpose W)=mat3One := by
  have T:=mat3_inv_unique W (mat3Transpose W) (mat3Inv W) h
    (mat3_inv_right W (orthogonal_det_nonzero W h))
  rw [T,mat3_inv_right W (orthogonal_det_nonzero W h)]

theorem mat3_left_cancel (A B C : TraceMat3 K) (hA:mat3Det A≠0)
    (H : mat3Mul A B=mat3Mul A C) : B=C := by
  have E:=congrArg (mat3Mul (mat3Inv A)) H
  rwa [←mat3_mul_assoc,←mat3_mul_assoc,mat3_inv_left A hA,mat3_one_left,mat3_one_left] at E

theorem mat3_commuting_inverse (A B : TraceMat3 K) (hB:mat3Det B≠0)
    (h : mat3Mul A B=mat3Mul B A) :
    mat3Mul A (mat3Inv B)=mat3Mul (mat3Inv B) A := by
  apply mat3_left_cancel B _ _ hB
  rw [←mat3_mul_assoc,←h,mat3_mul_assoc,mat3_inv_right B hB,mat3_one_right,
    ←mat3_mul_assoc,mat3_inv_right B hB,mat3_one_left]

def plusFrame (A : TraceMat3 K) := mat3Add mat3One A
def minusFrame (A : TraceMat3 K) := mat3Sub mat3One A
def fromMinusOne (A : TraceMat3 K) := mat3Sub A mat3One
def skew3 (A : TraceMat3 K) : Prop := mat3Transpose A=mat3Neg A

theorem plus_minus_commute (A : TraceMat3 K) :
    mat3Mul (plusFrame A) (minusFrame A)=mat3Mul (minusFrame A) (plusFrame A) := by
  apply mat3_ext <;> simp only [plusFrame,minusFrame,mat3Mul,mat3Sub,mat3Add,mat3Neg,mat3One] <;> grind

theorem plus_from_minus_commute (A : TraceMat3 K) :
    mat3Mul (plusFrame A) (fromMinusOne A)=mat3Mul (fromMinusOne A) (plusFrame A) := by
  apply mat3_ext <;> simp only [plusFrame,fromMinusOne,mat3Mul,mat3Sub,mat3Add,mat3Neg,mat3One] <;> grind

theorem skew_plus_transpose (A : TraceMat3 K) (h:skew3 A) :
    mat3Transpose (plusFrame A)=minusFrame A := by
  unfold skew3 at h
  unfold plusFrame minusFrame mat3Sub
  rw [mat3_transpose_add,mat3_transpose_one,h]

theorem skew_minus_transpose (A : TraceMat3 K) (h:skew3 A) :
    mat3Transpose (minusFrame A)=plusFrame A := by
  rw [←skew_plus_transpose A h,mat3_transpose_involutive]

def cayley3 (A : TraceMat3 K) : TraceMat3 K :=
  mat3Mul (plusFrame A) (mat3Inv (minusFrame A))

def inverseCayley3 (W : TraceMat3 K) : TraceMat3 K :=
  mat3Mul (fromMinusOne W) (mat3Inv (plusFrame W))

theorem cayley_is_orthogonal (A : TraceMat3 K) (h:skew3 A)
    (hU:mat3Det (minusFrame A)≠0) : orthogonal3 (cayley3 A) := by
  have hV:mat3Det (plusFrame A)≠0 := by
    rw [←skew_minus_transpose A h,mat3_det_transpose]
    exact hU
  unfold orthogonal3 mat3Gram cayley3
  rw [mat3_transpose_product,←mat3_inverse_transpose _ hU,skew_minus_transpose A h,
    skew_plus_transpose A h]
  rw [mat3_mul_assoc,←mat3_mul_assoc (minusFrame A) (plusFrame A) (mat3Inv (minusFrame A)),
    ←plus_minus_commute,mat3_mul_assoc (plusFrame A) (minusFrame A) (mat3Inv (minusFrame A)),
    mat3_inv_right _ hU,mat3_one_right,mat3_inv_left _ hV]

theorem inverse_cayley_skew (W : TraceMat3 K) (h:orthogonal3 W)
    (hU:mat3Det (plusFrame W)≠0) : skew3 (inverseCayley3 W) := by
  let U:=plusFrame W
  let V:=fromMinusOne W
  let B:=inverseCayley3 W
  have comm:mat3Mul U V=mat3Mul V U := plus_from_minus_commute W
  have BC:mat3Mul B U=V := by
    unfold B inverseCayley3
    rw [mat3_mul_assoc,mat3_inv_left _ hU,mat3_one_right]
  have CB:mat3Mul U B=V := by
    unfold B inverseCayley3
    change mat3Mul U (mat3Mul V (mat3Inv U))=V
    rw [←mat3_mul_assoc,comm,mat3_mul_assoc,mat3_inv_right U hU,mat3_one_right]
  have UT:mat3Transpose U=mat3Mul (mat3Transpose W) U := by
    change mat3Transpose (mat3Add mat3One W)=mat3Mul (mat3Transpose W) (mat3Add mat3One W)
    rw [mat3_transpose_add,mat3_transpose_one,mat3_mul_add,mat3_one_right,
      show mat3Mul (mat3Transpose W) W=mat3One from h]
    exact mat3_add_comm _ _
  have VT:mat3Transpose V=mat3Neg (mat3Mul (mat3Transpose W) V) := by
    change mat3Transpose (mat3Sub W mat3One)=mat3Neg (mat3Mul (mat3Transpose W) (mat3Sub W mat3One))
    rw [mat3_transpose_sub,mat3_transpose_one,mat3_mul_sub,mat3_one_right,
      show mat3Mul (mat3Transpose W) W=mat3One from h]
    apply mat3_ext <;> simp only [mat3Sub,mat3Add,mat3Neg] <;> grind
  have L : mat3Mul (mat3Transpose U) (mat3Transpose B)=mat3Transpose V := by
    rw [←mat3_transpose_product,BC]
  have R : mat3Mul (mat3Transpose U) (mat3Neg B)=mat3Transpose V := by
    rw [UT,mat3_mul_neg,mat3_mul_assoc,CB,←VT]
  unfold skew3
  change mat3Transpose B=mat3Neg B
  apply mat3_left_cancel (mat3Transpose U) _ _ (by rwa [mat3_det_transpose])
  exact L.trans R.symm

theorem cayley_inverse_minus (W : TraceMat3 K) (hU:mat3Det (plusFrame W)≠0) :
    minusFrame (inverseCayley3 W)=mat3Scale 2 (mat3Inv (plusFrame W)) := by
  let U:=plusFrame W
  let V:=fromMinusOne W
  have H:mat3Sub U V=mat3Scale 2 mat3One := by
    unfold U V plusFrame fromMinusOne
    apply mat3_ext <;> simp only [mat3Sub,mat3Add,mat3Neg,mat3Scale,mat3One] <;> grind
  unfold minusFrame inverseCayley3
  change mat3Sub mat3One (mat3Mul V (mat3Inv U))=_
  rw [←mat3_inv_right U hU,←mat3_sub_mul]
  -- the rewritten unit occurs only in the minuend, giving U−V.
  change mat3Mul (mat3Sub U V) (mat3Inv U)=_
  rw [H,mat3_scale_mul,mat3_one_left]

theorem cayley_inverse_plus (W : TraceMat3 K) (hU:mat3Det (plusFrame W)≠0) :
    plusFrame (inverseCayley3 W)=mat3Scale 2 (mat3Mul W (mat3Inv (plusFrame W))) := by
  let U:=plusFrame W
  let V:=fromMinusOne W
  have H:mat3Add U V=mat3Scale 2 W := by
    unfold U V plusFrame fromMinusOne
    apply mat3_ext <;> simp only [mat3Sub,mat3Add,mat3Neg,mat3Scale,mat3One] <;> grind
  unfold plusFrame inverseCayley3
  change mat3Add mat3One (mat3Mul V (mat3Inv U))=_
  change mat3Add mat3One (mat3Mul V (mat3Inv U))=mat3Scale 2 (mat3Mul W (mat3Inv U))
  calc
    _=mat3Add (mat3Mul U (mat3Inv U)) (mat3Mul V (mat3Inv U)) := by rw [mat3_inv_right U hU]
    _=mat3Mul (mat3Add U V) (mat3Inv U) := (mat3_add_mul ..).symm
    _=_ := by rw [H,mat3_scale_mul]

theorem cayley_inverse_reconstruction (W : TraceMat3 K)
    (hU:mat3Det (plusFrame W)≠0) (h2:(2:K)≠0) :
    let A:=inverseCayley3 W
    mat3Det (minusFrame A)≠0 ∧ cayley3 A=W := by
  dsimp only
  have hA:mat3Det (minusFrame (inverseCayley3 W))≠0 := by
    rw [cayley_inverse_minus W hU,mat3_det_scale]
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
  refine ⟨hA,?_⟩
  have E:mat3Mul W (minusFrame (inverseCayley3 W))=plusFrame (inverseCayley3 W) := by
    rw [cayley_inverse_minus W hU,cayley_inverse_plus W hU,mat3_mul_scale]
  unfold cayley3
  rw [←E,mat3_mul_assoc,mat3_inv_right _ hA,mat3_one_right]

def skewFromThree (a b c : K) : TraceMat3 K := ⟨0,a,b,-a,0,c,-b,-c,0⟩

theorem skew_from_three (a b c:K) : skew3 (skewFromThree a b c) := by
  unfold skew3
  apply mat3_ext <;> simp only [mat3Transpose,mat3Neg,skewFromThree] <;> grind

theorem skew_three_coordinates (A : TraceMat3 K) (hA:skew3 A) (h2:(2:K)≠0) :
    A=skewFromThree A.b A.c A.f := by
  have H0:=congrArg TraceMat3.a hA
  have H1:=congrArg TraceMat3.e hA
  have H2:=congrArg TraceMat3.i hA
  have H3:=congrArg TraceMat3.b hA
  have H4:=congrArg TraceMat3.c hA
  have H5:=congrArg TraceMat3.f hA
  simp only [mat3Transpose,mat3Neg] at H0 H1 H2 H3 H4 H5
  apply mat3_ext <;> simp only [skewFromThree] <;> grind

#print axioms mat3_det_product
#print axioms orthogonal_right_inverse
#print axioms cayley_is_orthogonal
#print axioms inverse_cayley_skew
#print axioms cayley_inverse_reconstruction
#print axioms skew_three_coordinates
end LQG.SpinFoam.ClosedTransport
