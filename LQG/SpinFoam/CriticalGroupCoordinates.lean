import LQG.SpinFoam.BenchmarkGroupRigidity
import LQG.SpinFoam.WedgeMixedHessian
import LQG.SpinFoam.SingularFaceFrame

/-! Spinor-frame charts for an arbitrary actual critical wedge: align its
physical boundary rays by SU₂ endpoint rotations. The common spinor chart
depends only on the source frame and ray. In it the exact relative Hermitian
normal product is diagonal. This is the bridge from the local mixed
Hessian to common Lie-algebra coordinates at a glued vertex. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Laplace
open scoped Matrix
noncomputable section

def adjFrame(X:Frame):Frame:=⟨X.valᴴ,by rw [det_conjTranspose,X.property,star_one]⟩
theorem adj_product(X Y:Frame):adjFrame (X*Y)=adjFrame Y*adjFrame X:=by
  apply Subtype.ext;exact conjTranspose_mul _ _
def gramFrame(X:Frame):Frame:=X*adjFrame X
theorem gram_value(X:Frame):(gramFrame X).val=boostGram X:=rfl
theorem axes_adjoint(ξ:Spinor)(h:sizeSq ξ=1):adjFrame (unitAxes ξ h)=(unitAxes ξ h)⁻¹:=by
  apply Subtype.ext;change (unitAxes ξ h).valᴴ=(unitAxes ξ h).val.adjugate
  ext i j;fin_cases i <;> fin_cases j <;> simp [unitAxes,alignBasis,antipode,conjTranspose_apply,adjugate_fin_two]
theorem axes_gram(X:Frame)(ξ:Spinor)(h:sizeSq ξ=1):gramFrame (X*unitAxes ξ h)=gramFrame X:=by
  simp [gramFrame,adj_product,axes_adjoint,mul_assoc]

def conjugate(C:Frame)(V:Mat2):Mat2:=C.val*V*C⁻¹.val
theorem conjugate_product(C:Frame)(X Y:Mat2):conjugate C (X*Y)=conjugate C X*conjugate C Y:=by
  have cancel:C⁻¹.val*C.val=(1:Mat2):=by change (C⁻¹*C).val=_;simp
  simp only [conjugate,mul_assoc,←mul_assoc C⁻¹.val C.val,cancel,Matrix.one_mul,Matrix.mul_one]
theorem undo_conjugate(C:Frame)(V:Mat2):conjugate C⁻¹ (conjugate C V)=V:=by
  have cancel:C⁻¹.val*C.val=(1:Mat2):=by change (C⁻¹*C).val=_;simp
  simp only [conjugate,inv_inv,mul_assoc,←mul_assoc C⁻¹.val C.val,cancel,Matrix.one_mul,Matrix.mul_one]
theorem conjugate_sub(C:Frame)(V W:Mat2):conjugate C (V-W)=conjugate C V-conjugate C W:=by
  simp only [conjugate,mul_sub,sub_mul]

def commonChart(X:Frame)(ξ:Spinor)(h:sizeSq ξ=1):Frame:=adjFrame (X*unitAxes ξ h)
def readJet (M:Mat2):Jet:=⟨M 0 0,M 0 1,M 1 0⟩
def localVelocity(C:Frame)(V:Mat2):Jet:=readJet (conjugate C V)

theorem frame_normal_pair(X Y:Frame):normalPair X Y=((gramFrame X)⁻¹*gramFrame Y).val:=rfl
theorem group_normal_cancel(P D:Frame):
   adjFrame P*((gramFrame P)⁻¹*gramFrame (P*D))*(adjFrame P)⁻¹=gramFrame D:=by
  simp only [gramFrame,adj_product,_root_.mul_inv_rev];group
theorem transported_gram(X Y P Q D:Frame)(px:gramFrame P=gramFrame X)(qy:gramFrame Q=gramFrame Y)(eq:Q=P*D):
    conjugate (adjFrame P) (normalPair X Y)=(gramFrame D).val:=by
  rw [frame_normal_pair,←px,←qy,eq];exact congrArg (fun K:Frame=>K.val) (group_normal_cancel P D)
theorem undiagonalize (X Y U V D:Frame)(e:U⁻¹*(X⁻¹*Y)*V=D):Y*V=(X*U)*D:=by rw [←e];group

theorem normal_in_chart {X Y:Frame}{z ξ η:Spinor}(nz:z≠(0,0))(f:sizeSq ξ=1)(b:sizeSq η=1)
    (sat:lorentzRatio X Y z ξ η=1)(grad:∀w,tangentGap X Y z w=0):
   ∃s:ℂ,∃hs:s≠0,conjugate (commonChart X ξ f) (normalPair X Y)=(gramFrame (Laplace.diagonal s hs)).val:=by
  obtain ⟨s,hs,g,h⟩:=singular_pair nz f b sat grad
  have eq:=diagonal_for_pair (X⁻¹*Y) f ((sizeSq_antipode η).trans b) hs g h
  exact ⟨s,hs,transported_gram _ _ _ _ _ (axes_gram X ξ f) (axes_gram Y (antipode η) _) (undiagonalize _ _ _ _ _ eq)⟩

theorem diagonal_commutes (M:Mat2){s:ℂ}(hs:s≠0)(b:M 0 1=0)(c:M 1 0=0):
    M*(gramFrame (Laplace.diagonal s hs)).val=(gramFrame (Laplace.diagonal s hs)).val*M:=by
  change M*((Laplace.diagonal s hs).val*(Laplace.diagonal s hs).valᴴ)=((Laplace.diagonal s hs).val*(Laplace.diagonal s hs).valᴴ)*M
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [Laplace.diagonal,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,conjTranspose_apply,b,c] <;> ring

theorem actual_null_centralizes{X Y:Frame}{z ξ η:Spinor}(nz:z≠(0,0))(f:sizeSq ξ=1)(b:sizeSq η=1)
  (sat:lorentzRatio X Y z ξ η=1)(grad:∀w,tangentGap X Y z w=0)(v u:Mat2)
  (upper:(localVelocity (commonChart X ξ f) v).b=(localVelocity (commonChart X ξ f) u).b)
  (lower:(localVelocity (commonChart X ξ f) v).c=(localVelocity (commonChart X ξ f) u).c):
  (v-u)*normalPair X Y=normalPair X Y*(v-u):=by
  let C:=commonChart X ξ f
  obtain ⟨s,hs,e⟩:=normal_in_chart nz f b sat grad
  change conjugate C (normalPair X Y)=_ at e
  have hb:(conjugate C (v-u)) 0 1=0:=by rw [conjugate_sub];exact sub_eq_zero.mpr upper
  have hc:(conjugate C (v-u)) 1 0=0:=by rw [conjugate_sub];exact sub_eq_zero.mpr lower
  have h:=diagonal_commutes (conjugate C (v-u)) hs hb hc
  rw [←e,←conjugate_product,←conjugate_product] at h
  simpa only [undo_conjugate] using congrArg (conjugate C⁻¹) h

#print axioms normal_in_chart
#print axioms actual_null_centralizes
end
end LQG.SpinFoam.GroupHessian
