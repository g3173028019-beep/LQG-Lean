import LQG.SpinFoam.MelonWeylLossQuadratic
import LQG.SpinFoam.MelonParabolicFace
import LQG.SpinFoam.MelonRegularFaceLoss

/-! Attach the independently checked real-component Gram quadratic
loss to the actual complex Schur-reduced return. The adapted
projective rays may have nonunit homogeneous coordinates; normalized
endpoint determinants remove those scales exactly. Both the regular
and Jordan expressions use the true four Lorentz frames, and the
positive size products are the norms of the two transported
projective rays. Pending Mathlib. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

abbrev RC := ClosedTransport.WeylNorm.C ℝ

def toRC (z : ℂ) : RC := (z.re,z.im)

lemma rc_mul (z w : ℂ) :
    ClosedTransport.WeylNorm.cmul (toRC z) (toRC w)=toRC (z*w) := by
  apply Prod.ext <;> simp [toRC,ClosedTransport.WeylNorm.cmul,mul_re,mul_im]

lemma rc_sub (z w : ℂ) :
    ClosedTransport.WeylNorm.csub (toRC z) (toRC w)=toRC (z-w) := by
  apply Prod.ext <;> simp [toRC,ClosedTransport.WeylNorm.csub,sub_re,sub_im]

lemma rc_add (z w : ℂ) :
    ClosedTransport.WeylNorm.cadd (toRC z) (toRC w)=toRC (z+w) := by
  apply Prod.ext <;> simp [toRC,ClosedTransport.WeylNorm.cadd,add_re,add_im]

lemma rc_magnitude (z : ℂ) :
    ClosedTransport.WeylNorm.magnitudeSq (toRC z)=normSq z := by
  simp [ClosedTransport.WeylNorm.magnitudeSq,toRC,normSq_apply,pow_two]

def adaptedFrontSize (X U : Frame) (z0 z1 : Spinor) (u v : ℂ) : ℝ :=
  sizeSq (transport U (matchedEigenChart X U z0 z1 v))*
    sizeSq (transport X (affineEigenChart z0 z1 u))

def adaptedBackSize (X Y U V : Frame) (z0 z1 : Spinor) (u v : ℂ) : ℝ :=
  sizeSq (transport V (matchedEigenChart X U z0 z1 v))*
    sizeSq (transport Y (affineEigenChart z0 z1 u))

structure AdaptedPhysicalPair (x : XY) (e : Internal) (z0 z1 : Spinor) (u v : ℂ) where
  α : ℂ
  β : ℂ
  α0 : α≠0
  β0 : β≠0
  independent : areaDet z0 z1≠0
  front_chart : chart (x.1.2 e)=scale α (affineEigenChart z0 z1 u)
  back_chart : chart (x.2.2 e)=scale β
    (matchedEigenChart (fixLast x.1.1 e.1.1.1) (fixLast x.2.1 e.1.1.1) z0 z1 v)

def faceFrontFrame (x:XY) (e:Internal) : Frame := fixLast x.1.1 e.1.1.1
def faceBackFrame (x:XY) (e:Internal) : Frame := fixLast x.1.1 e.1.1.2
def secondFrontFrame (x:XY) (e:Internal) : Frame := fixLast x.2.1 e.1.1.1
def secondBackFrame (x:XY) (e:Internal) : Frame := fixLast x.2.1 e.1.1.2

def frontSizePhysical (x:XY) (e:Internal) (z0 z1:Spinor) (u v:ℂ) :=
  adaptedFrontSize (faceFrontFrame x e) (secondFrontFrame x e) z0 z1 u v

def backSizePhysical (x:XY) (e:Internal) (z0 z1:Spinor) (u v:ℂ) :=
  adaptedBackSize (faceFrontFrame x e) (faceBackFrame x e) (secondFrontFrame x e) (secondBackFrame x e) z0 z1 u v

lemma adapted_front_size_pos (X U:Frame) (z0 z1:Spinor) (u v:ℂ) (h:areaDet z0 z1≠0) :
    0<adaptedFrontSize X U z0 z1 u v := by
  unfold adaptedFrontSize matchedEigenChart
  exact mul_pos (sizeSq_pos (transport_ne_zero _ (transport_ne_zero _ (transport_ne_zero _
    (eigen_chart_nonzero h v))))) (sizeSq_pos (transport_ne_zero _ (eigen_chart_nonzero h u)))

lemma adapted_back_size_pos (X Y U V:Frame) (z0 z1:Spinor) (u v:ℂ) (h:areaDet z0 z1≠0) :
    0<adaptedBackSize X Y U V z0 z1 u v := by
  unfold adaptedBackSize matchedEigenChart
  exact mul_pos (sizeSq_pos (transport_ne_zero _ (transport_ne_zero _ (transport_ne_zero _
    (eigen_chart_nonzero h v))))) (sizeSq_pos (transport_ne_zero _ (eigen_chart_nonzero h u)))

lemma physical_front_det_normalized {x:XY} {e:Internal} {z0 z1:Spinor} {u v:ℂ}
    (P:AdaptedPhysicalPair x e z0 z1 u v) :
    faceDefect x e false=normSq (areaDet z0 z1)*normSq (u-v)/frontSizePhysical x e z0 z1 u v := by
  let X:=faceFrontFrame x e
  let U:=secondFrontFrame x e
  let a:=affineEigenChart z0 z1 u
  let b:=matchedEigenChart X U z0 z1 v
  have H : faceDefect x e false=normalizedDefect (transport U b) (transport X a) := by
    unfold faceDefect endpoint
    simp only [if_false,P.front_chart,P.back_chart,transport_scale]
    exact normalized_defect_scale P.β P.α P.β0 P.α0 _ _
  rw [H,normalizedDefect,front_determinant_coordinates,normSq_mul]
  rfl

lemma physical_regular_back_det_normalized {x:XY} {e:Internal} {z0 z1:Spinor} {u v:ℂ}
    (P:AdaptedPhysicalPair x e z0 z1 u v)
    (r s:ℂ) (h0:transport (relativeFaceHolonomy x e) z0=scale r z0)
    (h1:transport (relativeFaceHolonomy x e) z1=scale s z1) :
    faceDefect x e true=normSq (areaDet z0 z1)*normSq (r*u-s*v)/backSizePhysical x e z0 z1 u v := by
  let X:=faceFrontFrame x e
  let Y:=faceBackFrame x e
  let U:=secondFrontFrame x e
  let V:=secondBackFrame x e
  let a:=affineEigenChart z0 z1 u
  let b:=matchedEigenChart X U z0 z1 v
  have H : faceDefect x e true=normalizedDefect (transport V b) (transport Y a) := by
    unfold faceDefect endpoint
    simp only [if_true,P.front_chart,P.back_chart,transport_scale]
    exact normalized_defect_scale P.β P.α P.β0 P.α0 _ _
  rw [H,normalizedDefect,back_determinant_coordinates X Y U V z0 z1 r s h0 h1,normSq_mul]
  rfl

lemma physical_parabolic_back_det_normalized {x:XY} {e:Internal} {z0 z1:Spinor} {u v:ℂ}
    (P:AdaptedPhysicalPair x e z0 z1 u v)
    (r κ:ℂ) (h0:transport (relativeFaceHolonomy x e) z0=scale r z0)
    (h1:transport (relativeFaceHolonomy x e) z1=spinAdd (scale κ z0) (scale r z1)) :
    faceDefect x e true=normSq (areaDet z0 z1)*normSq (r*(u-v)+κ*u*v)/backSizePhysical x e z0 z1 u v := by
  let X:=faceFrontFrame x e
  let Y:=faceBackFrame x e
  let U:=secondFrontFrame x e
  let V:=secondBackFrame x e
  let a:=affineEigenChart z0 z1 u
  let b:=matchedEigenChart X U z0 z1 v
  have H : faceDefect x e true=normalizedDefect (transport V b) (transport Y a) := by
    unfold faceDefect endpoint
    simp only [if_true,P.front_chart,P.back_chart,transport_scale]
    exact normalized_defect_scale P.β P.α P.β0 P.α0 _ _
  rw [H,normalizedDefect,jordan_back_determinant X Y U V z0 z1 r κ h0 h1,normSq_mul]
  rfl

lemma loss_square_actual (γ:ℝ) (x:XY) (e:Internal) :
    ‖returnPhase γ x e‖^2=(1-faceDefect x e false)*(1-faceDefect x e true) := by
  have H:=exact_return_loss_sq γ x e
  linear_combination -H

theorem actual_regular_loss_quadratic (γ : ℝ) {x:XY} {e:Internal} {z0 z1:Spinor} {u v:ℂ}
    (P:AdaptedPhysicalPair x e z0 z1 u v)
    (r s:ℂ) (h0:transport (relativeFaceHolonomy x e) z0=scale r z0)
    (h1:transport (relativeFaceHolonomy x e) z1=scale s z1) :
    let dSq:=normSq (areaDet z0 z1)
    let Mf:=frontSizePhysical x e z0 z1 u v
    let Mb:=backSizePhysical x e z0 z1 u v
    let R:=‖returnPhase γ x e‖
    1-R=DampedDerivative.quadraticFour
      (DampedDerivative.regularLossCoefficient (toRC r) (toRC s)
        (dSq/(Mf*(1+R))) (dSq*(1-faceDefect x e false)/(Mb*(1+R))))
      (DampedDerivative.realVec4 (toRC u) (toRC v)) := by
  dsimp only
  apply DampedDerivative.normalized_regular_loss_quadratic
  · exact (adapted_front_size_pos _ _ _ _ _ _ P.independent).ne'
  · exact (adapted_back_size_pos _ _ _ _ _ _ _ _ P.independent).ne'
  · exact norm_nonneg _
  · simpa only [rc_sub,rc_magnitude] using physical_front_det_normalized P
  · simpa only [rc_mul,rc_sub,rc_magnitude] using physical_regular_back_det_normalized P r s h0 h1
  · exact loss_square_actual γ x e

theorem actual_parabolic_loss_quadratic (γ : ℝ) {x:XY} {e:Internal} {z0 z1:Spinor} {u v:ℂ}
    (P:AdaptedPhysicalPair x e z0 z1 u v)
    (r κ:ℂ) (h0:transport (relativeFaceHolonomy x e) z0=scale r z0)
    (h1:transport (relativeFaceHolonomy x e) z1=spinAdd (scale κ z0) (scale r z1)) :
    let dSq:=normSq (areaDet z0 z1)
    let Mf:=frontSizePhysical x e z0 z1 u v
    let Mb:=backSizePhysical x e z0 z1 u v
    let R:=‖returnPhase γ x e‖
    1-R=DampedDerivative.quadraticFour
      (DampedDerivative.parabolicLossCoefficient (toRC r) (toRC κ) (toRC v)
        (dSq/(Mf*(1+R))) (dSq*(1-faceDefect x e false)/(Mb*(1+R))))
      (DampedDerivative.realVec4 (toRC (u-v)) (toRC (v*v))) := by
  dsimp only
  have H := DampedDerivative.normalized_parabolic_loss_quadratic (toRC r) (toRC κ) (toRC u) (toRC v)
    (normSq (areaDet z0 z1)) (frontSizePhysical x e z0 z1 u v) (backSizePhysical x e z0 z1 u v)
    ‖returnPhase γ x e‖ (faceDefect x e false) (faceDefect x e true)
    (adapted_front_size_pos _ _ _ _ _ _ P.independent).ne'
    (adapted_back_size_pos _ _ _ _ _ _ _ _ P.independent).ne'
    (norm_nonneg _)
    (by simpa only [rc_sub,rc_magnitude] using physical_front_det_normalized P)
    (by simpa only [rc_mul,rc_sub,rc_add,rc_magnitude,mul_assoc] using physical_parabolic_back_det_normalized P r κ h0 h1)
    (loss_square_actual γ x e)
  simpa only [rc_sub,rc_mul] using H

#print axioms actual_regular_loss_quadratic
#print axioms actual_parabolic_loss_quadratic
end
end LQG.SpinFoam.Melon
