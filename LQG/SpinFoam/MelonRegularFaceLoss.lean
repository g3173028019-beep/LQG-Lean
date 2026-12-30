import LQG.SpinFoam.MelonModulusDefect

/-! Quantitative suppression near a noncentral semisimple *actual* face.
At fixed Lorentz frames the four-real-dimensional transverse chart has
quadratic modulus loss, with an explicit lower bound that degenerates
as the transport eigenvalues coalesce. No global-in-boost or uniform
over the discriminant claim. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

def chartCondition (d r0 r1 : ℂ) : ℝ :=
  2*(2+‖r0‖^2+‖r1‖^2)/‖d*(r0-r1)‖^2

lemma chart_condition_positive (d r0 r1 : ℂ) (hd : d≠0) (hr : r0≠r1) :
    0<chartCondition d r0 r1 := by
  have H := norm_pos_iff.mpr (mul_ne_zero hd (sub_ne_zero.mpr hr))
  unfold chartCondition
  exact div_pos (mul_pos (by norm_num) (by nlinarith only [sq_nonneg ‖r0‖,sq_nonneg ‖r1‖]))
    (pow_pos H _)

lemma inverse_row_bound (r f g D : ℂ) (hD : D≠0) :
    ‖(g-r*f)/D‖^2≤(2*(‖g‖^2+‖r‖^2*‖f‖^2))/‖D‖^2 := by
  rw [norm_div,div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have H : ‖g-r*f‖≤‖g‖+‖r‖*‖f‖ := by simpa only [norm_mul] using norm_sub_le g (r*f)
  have Hn : 0≤‖g‖+‖r‖*‖f‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have S : ‖g-r*f‖^2≤(‖g‖+‖r‖*‖f‖)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr H) (add_nonneg Hn (norm_nonneg (g-r*f)))]
  nlinarith only [S,sq_nonneg (‖g‖-‖r‖*‖f‖)]

theorem eigen_chart_coercive (d r0 r1 u v : ℂ) (hd : d≠0) (hr : r0≠r1) :
    ‖u‖^2+‖v‖^2 ≤ chartCondition d r0 r1 *
      (‖d*(u-v)‖^2+‖d*(r0*u-r1*v)‖^2) := by
  let F := d*(u-v)
  let G := d*(r0*u-r1*v)
  let D := d*(r0-r1)
  have hD : D≠0 := mul_ne_zero hd (sub_ne_zero.mpr hr)
  obtain ⟨U,V⟩ := eigen_chart_inverse d r0 r1 u v hd hr
  change u=(G-r1*F)/D at U
  change v=(G-r0*F)/D at V
  have A := inverse_row_bound r1 F G D hD
  have B := inverse_row_bound r0 F G D hD
  rw [←U] at A
  rw [←V] at B
  change ‖u‖^2+‖v‖^2≤
    (2*(2+‖r0‖^2+‖r1‖^2)/‖D‖^2)*(‖F‖^2+‖G‖^2)
  calc
    _ ≤ 2*(‖G‖^2+‖r1‖^2*‖F‖^2)/‖D‖^2+
        2*(‖G‖^2+‖r0‖^2*‖F‖^2)/‖D‖^2 := add_le_add A B
    _ ≤ _ := by
      rw [←add_div,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [sq_nonneg ‖F‖,
        mul_nonneg (sq_nonneg ‖r0‖) (sq_nonneg ‖G‖),
        mul_nonneg (sq_nonneg ‖r1‖) (sq_nonneg ‖G‖)]

lemma projective_affine_normalization (z : Spinor) (hz : z.1≠0) :
    chart (z.2/z.1)=scale z.1⁻¹ z := by
  apply Prod.ext
  · simp [chart,scale,hz]
  · simp [chart,scale,div_eq_mul_inv,mul_comm]

/-- The actual projective rays are expressed in the two eigenbasis
charts; homogeneous scaling is removed from the determinant defect.
The bound needs only local upper bounds on the adapted spinor norms. -/
theorem actual_regular_face_loss (γ : ℝ) (x : XY) (e : Internal)
    (z0 z1 : Spinor) (r0 r1 u v α β : ℂ)
    (hd : areaDet z0 z1≠0) (hr : r0≠r1) (hα : α≠0) (hβ : β≠0)
    (h0 : transport (relativeFaceHolonomy x e) z0=scale r0 z0)
    (h1 : transport (relativeFaceHolonomy x e) z1=scale r1 z1)
    (first : chart (x.1.2 e)=scale α (affineEigenChart z0 z1 u))
    (second : chart (x.2.2 e)=scale β
      (matchedEigenChart (fixLast x.1.1 e.1.1.1) (fixLast x.2.1 e.1.1.1) z0 z1 v))
    (M : ℝ) (hM : 0<M)
    (bounded : let X:=fixLast x.1.1 e.1.1.1; let Y:=fixLast x.1.1 e.1.1.2
     let U:=fixLast x.2.1 e.1.1.1; let V:=fixLast x.2.1 e.1.1.2
     let a:=affineEigenChart z0 z1 u; let b:=matchedEigenChart X U z0 z1 v
     sizeSq (transport U b)*sizeSq (transport X a)≤M ∧
       sizeSq (transport V b)*sizeSq (transport Y a)≤M) :
    (‖u‖^2+‖v‖^2)/(4*M*chartCondition (areaDet z0 z1) r0 r1)≤
      1-‖returnPhase γ x e‖ := by
  let X:=fixLast x.1.1 e.1.1.1
  let Y:=fixLast x.1.1 e.1.1.2
  let U:=fixLast x.2.1 e.1.1.1
  let V:=fixLast x.2.1 e.1.1.2
  let a:=affineEigenChart z0 z1 u
  let b:=matchedEigenChart X U z0 z1 v
  let d:=areaDet z0 z1
  let C:=chartCondition d r0 r1
  have hA : a≠(0,0) := eigen_chart_nonzero hd _
  have hB : b≠(0,0) := transport_ne_zero _ (transport_ne_zero _ (eigen_chart_nonzero hd _))
  have front : faceDefect x e false=normalizedDefect (transport U b) (transport X a) := by
    unfold faceDefect endpoint
    simp only [if_false,first,second,transport_scale]
    exact normalized_defect_scale β α hβ hα _ _
  have back : faceDefect x e true=normalizedDefect (transport V b) (transport Y a) := by
    unfold faceDefect endpoint
    simp only [if_true,first,second,transport_scale]
    exact normalized_defect_scale β α hβ hα _ _
  have H0 := front_determinant_coordinates X U z0 z1 u v
  have H1 := back_determinant_coordinates X Y U V z0 z1 r0 r1 h0 h1 u v
  have hF : ‖d*(u-v)‖^2/M≤faceDefect x e false := by
    rw [front,normalizedDefect,←H0,normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (sizeSq_pos (transport_ne_zero _ hB)) (sizeSq_pos (transport_ne_zero _ hA))) bounded.1
  have hG : ‖d*(r0*u-r1*v)‖^2/M≤faceDefect x e true := by
    rw [back,normalizedDefect,←H1,normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (sizeSq_pos (transport_ne_zero _ hB)) (sizeSq_pos (transport_ne_zero _ hA))) bounded.2
  have Cpos : 0<C := chart_condition_positive d r0 r1 hd hr
  have L := eigen_chart_coercive d r0 r1 u v hd hr
  have B := (return_loss_comparable γ x e).1
  change (‖u‖^2+‖v‖^2)/(4*M*C)≤_
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hM) Cpos)).mpr
  have E : ‖d*(u-v)‖^2+‖d*(r0*u-r1*v)‖^2 ≤
      M*(faceDefect x e false+faceDefect x e true) := by
    have F := (div_le_iff₀ hM).mp hF
    have G := (div_le_iff₀ hM).mp hG
    linarith
  have B' : faceDefect x e false+faceDefect x e true≤4*(1-‖returnPhase γ x e‖) := by linarith
  calc
    _ ≤ C*(‖d*(u-v)‖^2+‖d*(r0*u-r1*v)‖^2) := L
    _ ≤ C*(M*(faceDefect x e false+faceDefect x e true)) := mul_le_mul_of_nonneg_left E Cpos.le
    _ ≤ C*(M*(4*(1-‖returnPhase γ x e‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B' hM.le) Cpos.le
    _ = (1-‖returnPhase γ x e‖)*(4*M*C) := by ring

#print axioms eigen_chart_coercive
#print axioms actual_regular_face_loss
end
end LQG.SpinFoam.Melon
