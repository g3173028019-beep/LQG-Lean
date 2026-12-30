import LQG.SpinFoam.MelonRelativeCharacterChart

/-! Complex-volume Jacobian of the three spectator coordinates in the
actual Pauli-frame character chart. For W=(I+A)(I-A)⁻¹, its left Maurer
differential is WᵀdW=2 (I-A)⁻ᵀ dA (I-A)⁻¹. Pullback on skew matrices
is the exterior-square representation; its determinant is det(R)^2,
not det(R)^3. This accounts for the entire nonconstant orbit weight. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

/-- Columns are variations of skew entries 12,13,23; rows are the
matching entries in Rᵀ dA R. -/
def skewPullbackRows (R : TraceMat3 K) : TraceMat3 K :=
  ⟨R.a*R.e-R.d*R.b, R.a*R.h-R.g*R.b, R.d*R.h-R.g*R.e,
   R.a*R.f-R.d*R.c, R.a*R.i-R.g*R.c, R.d*R.i-R.g*R.f,
   R.b*R.f-R.e*R.c, R.b*R.i-R.h*R.c, R.e*R.i-R.h*R.f⟩

def volumeApply (F : TraceMat3 K) (a b c : K) : TraceVec K :=
  ⟨F.a*a+F.b*b+F.c*c,F.d*a+F.e*b+F.f*c,F.g*a+F.h*b+F.i*c⟩

theorem tangent_skew_congruence (R : TraceMat3 K) (a b c : K) :
    let v:=volumeApply (skewPullbackRows R) a b c
    mat3Mul (mat3Transpose R) (mat3Mul (skewFromThree a b c) R)=
      skewFromThree v.x v.y v.z := by
  dsimp only
  apply mat3_ext <;> simp only [skewFromThree,volumeApply,skewPullbackRows,mat3Mul,mat3Transpose] <;> grind

theorem skew_congruence_det (R : TraceMat3 K) :
    mat3Det (skewPullbackRows R)=(mat3Det R)^2 := by
  unfold mat3Det skewPullbackRows
  grind

theorem cayley_den_explicit (a b c : K) :
    mat3Det (minusFrame (skewFromThree a b c))=1+a^2+b^2+c^2 := by
  simp only [minusFrame,mat3Sub,mat3Add,mat3Neg,mat3One,mat3Det,skewFromThree];grind

theorem inverse_det_formula (R : TraceMat3 K) (h:mat3Det R≠0) :
    mat3Det (mat3Inv R)=(mat3Det R)⁻¹ := by
  have H:=congrArg mat3Det (mat3_inv_left R h)
  rw [mat3_det_product,mat3_det_one] at H
  grind

/-- dW, obtained by differentiating W(I−A)=I+A, is the unique
solution dW=(I+W)dA(I−A)⁻¹. This form does not invoke differentiation
of an inverse or any noncommuting simplification. -/
theorem cayley_implicit_velocity (A H V : TraceMat3 K) (hn:mat3Det (minusFrame A)≠0)
    (eq : mat3Mul V (minusFrame A)=mat3Mul (plusFrame (cayley3 A)) H) :
    V=mat3Mul (mat3Mul (plusFrame (cayley3 A)) H) (mat3Inv (minusFrame A)) := by
  rw [←eq,mat3_mul_assoc,mat3_inv_right _ hn,mat3_one_right]

/-- The chart satisfies (I+W)(I−A)=2I exactly. -/
theorem cayley_plus_times_minus (A : TraceMat3 K) (hn:mat3Det (minusFrame A)≠0) :
    mat3Mul (plusFrame (cayley3 A)) (minusFrame A)= mat3Scale 2 mat3One := by
  unfold plusFrame
  rw [mat3_add_mul,mat3_one_left]
  unfold cayley3
  rw [mat3_mul_assoc,mat3_inv_left _ hn,mat3_one_right]
  apply mat3_ext <;> simp only [minusFrame,plusFrame,mat3Sub,mat3Add,mat3Neg,mat3Scale,mat3One] <;> grind

theorem cayley_plus_eq_twice_inverse (A : TraceMat3 K) (hn:mat3Det (minusFrame A)≠0) :
    plusFrame (cayley3 A)=mat3Scale 2 (mat3Inv (minusFrame A)) := by
  have H:=congrArg (fun X=>mat3Mul X (mat3Inv (minusFrame A))) (cayley_plus_times_minus A hn)
  rwa [mat3_mul_assoc,mat3_inv_right _ hn,mat3_one_right,mat3_scale_mul,mat3_one_left] at H

theorem cayley_maurer_left_factor (A : TraceMat3 K) (hs:skew3 A) (hn:mat3Det (minusFrame A)≠0) :
    mat3Mul (mat3Transpose (cayley3 A)) (plusFrame (cayley3 A))=
      mat3Scale 2 (mat3Transpose (mat3Inv (minusFrame A))) := by
  have ho:=cayley_is_orthogonal A hs hn
  change mat3Mul (mat3Transpose (cayley3 A)) (cayley3 A)=mat3One at ho
  have hp:=congrArg mat3Transpose (cayley_plus_eq_twice_inverse A hn)
  change mat3Transpose (mat3Add mat3One (cayley3 A))=_ at hp
  rw [mat3_transpose_add,mat3_transpose_one] at hp
  unfold plusFrame
  rw [mat3_mul_add,mat3_one_right,ho,mat3_add_comm,hp]
  rfl

theorem cayley_maurer_velocity (A H V : TraceMat3 K) (hs:skew3 A) (hn:mat3Det (minusFrame A)≠0)
    (eq : mat3Mul V (minusFrame A)=mat3Mul (plusFrame (cayley3 A)) H) :
    mat3Mul (mat3Transpose (cayley3 A)) V=
      mat3Scale 2 (mat3Mul (mat3Transpose (mat3Inv (minusFrame A)))
        (mat3Mul H (mat3Inv (minusFrame A)))) := by
  rw [cayley_implicit_velocity A H V hn eq,←mat3_mul_assoc,←mat3_mul_assoc,
    cayley_maurer_left_factor A hs hn,mat3_scale_mul,mat3_scale_mul,mat3_mul_assoc]

def cayleyVolumeRows (A : TraceMat3 K) :=
  mat3Scale 2 (skewPullbackRows (mat3Inv (minusFrame A)))

/-- Signed holomorphic spectator volume. Squared modulus is the real
six-dimensional Jacobian for the orbit contribution. -/
theorem cayley_orbit_volume (a b c : K) (hn:1+a^2+b^2+c^2≠0) :
    mat3Det (cayleyVolumeRows (skewFromThree a b c)) = 8/(1+a^2+b^2+c^2)^2 := by
  have H:mat3Det (minusFrame (skewFromThree a b c))≠0 := by rwa [cayley_den_explicit]
  unfold cayleyVolumeRows
  rw [mat3_det_scale,skew_congruence_det,inverse_det_formula _ H,cayley_den_explicit]
  grind

#print axioms tangent_skew_congruence
#print axioms cayley_maurer_velocity
#print axioms cayley_orbit_volume
end LQG.SpinFoam.ClosedTransport
