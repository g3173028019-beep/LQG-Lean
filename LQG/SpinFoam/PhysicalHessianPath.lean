import LQG.SpinFoam.CriticalGroupCoordinates

/-! Pull the local Lie/CP¹ chart back to the genuine Lorentzian coherent
wedge at a critical face. The two compact boundary frames are fixed, the
spinor follows the same chart at both ends, and t=0 recovers the original
two SL₂(C) node labels. No independent fit of face axes. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Laplace
open scoped ComplexConjugate
noncomputable section

def endFrame(P U:Frame)(A:ℂ)(a:A≠0)(x:Jet)(t:ℝ):Frame:=P*frame A a x t*U⁻¹
def sharedRay(P:Frame)(w η:ℂ)(t s:ℝ):Spinor:=transport P⁻¹ (1,(t:ℂ)*w+(s:ℂ)*η)

theorem recover_ray(P:Frame)(w η:ℂ)(t s:ℝ):transport P (sharedRay P w η t s)=(1,(t:ℂ)*w+(s:ℂ)*η):=by
  rw [sharedRay,←transport_mul_frame,inv_mul_cancel];simp [transport]

theorem recover_end(P U:Frame){A:ℂ}(a:A≠0)(X:Jet)(w η:ℂ)(t s:ℝ):
  transport (endFrame P U A a X t) (sharedRay P w η t s)=transport U⁻¹ (along A X w t s η):=by
   rw [endFrame,transport_mul_frame,transport_mul_frame,recover_ray,true_transport]

theorem inverse_axes_size(ξ:Spinor)(f:sizeSq ξ=1)(z:Spinor):sizeSq (transport (unitAxes ξ f)⁻¹ z)=sizeSq z:=by
  have q:=axes_length ξ f (transport (unitAxes ξ f)⁻¹ z)
  rw [←transport_mul_frame,inv_mul_cancel] at q;simpa [transport] using q.symm

theorem source_herm(ξ:Spinor)(f:sizeSq ξ=1)(z:Spinor):herm (transport (unitAxes ξ f)⁻¹ z) ξ=herm z north:=by
  rw [herm_swap _ ξ,herm_adjoint_transport,axis_undo,←herm_swap]
theorem kernel_rotates(n:ℕ)(p:ℝ){ξ η:Spinor}(f:sizeSq ξ=1)(b:sizeSq η=1)(U V:Spinor):
  coherentKernel n p (transport (unitAxes ξ f)⁻¹ U) (transport (unitAxes (antipode η) ((sizeSq_antipode η).trans b))⁻¹ V) ξ η =
    coherentKernel n p U V north (reverseRay north):=by
  simp only [coherentKernel,angular,inverse_axes_size,source_herm,herm_adjoint_transport,axis_undo,reverse_of_anti]

theorem physical_kernel_path(n:ℕ)(p:ℝ)(P:Frame){ξ η:Spinor}(f:sizeSq ξ=1)(b:sizeSq η=1){A B:ℂ}(a:A≠0)(c:B≠0)
  (U V:Jet)(w ν:ℂ)(t s:ℝ):
  coherentKernel n p (transport (endFrame P (unitAxes ξ f) A a U t) (sharedRay P w ν t s))
    (transport (endFrame P (unitAxes (antipode η) ((sizeSq_antipode η).trans b)) B c V t) (sharedRay P w ν t s)) ξ η=
    pairKernel n p A B U V w ν t s:=by rw [recover_end,recover_end,kernel_rotates n p f b];rfl

theorem zero_end{A:ℂ}(a:A≠0)(x:Jet):frame A a x 0=Laplace.diagonal (conj A) (by simpa using a):=by
  apply Subtype.ext;ext i j;fin_cases i <;> fin_cases j <;> simp [frame,raw,Laplace.diagonal,Matrix.conjTranspose_apply]
theorem zero_source(X:Frame)(ξ:Spinor)(f:sizeSq ξ=1)(v:Jet):endFrame (X*unitAxes ξ f) (unitAxes ξ f) 1 one_ne_zero v 0=X:=by
  have d:frame 1 one_ne_zero v 0=1:=by rw [zero_end];apply Subtype.ext;ext i j;fin_cases i <;> fin_cases j <;>simp [Laplace.diagonal]
  rw [endFrame,d,mul_one];group

theorem zero_target {X Y:Frame}{ξ η:Spinor}(f:sizeSq ξ=1)(b:sizeSq η=1){s:ℂ}(s0:s≠0)
  (eq:(unitAxes ξ f)⁻¹*(X⁻¹*Y)*unitAxes (antipode η) ((sizeSq_antipode η).trans b)=Laplace.diagonal s s0)(v:Jet):
  endFrame (X*unitAxes ξ f) (unitAxes (antipode η) ((sizeSq_antipode η).trans b)) (conj s) (by simpa using s0) v 0=Y:=by
  rw [endFrame,zero_end]
  simpa only [conj_conj] using (show (X*unitAxes ξ f)*(Laplace.diagonal s s0)*(unitAxes (antipode η) _)⁻¹=Y by rw [←eq];group)

#print axioms physical_kernel_path
#print axioms zero_target
end
end LQG.SpinFoam.GroupHessian
