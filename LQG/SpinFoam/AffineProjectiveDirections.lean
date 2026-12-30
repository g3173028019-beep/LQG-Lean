import LQG.SpinFoam.ExteriorOscillatoryGap
import LQG.SpinFoam.SmoothReggeKernel

/-! Relate the two invariant horizontal tests to the actual affine
projective integral. In z=(1,u) coordinates the factor 1+|u|² converting
Jz to a coordinate derivative *cancels* the two radial unit-spinor
normalizations. Thus the vector field to integrate by parts is exactly
s_aff t_aff times a constant real chart direction. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Filter GroupHessian
open scoped ComplexConjugate Topology ContDiff
noncomputable section
def field(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor)(z:Spinor):ℂ:=faceK n p X Y z ξ η
theorem field_scale (n:ℕ)(p:ℝ)(X Y:Frame)(ξ η z:Spinor){c:ℂ}(cn:c≠0):
  field n p X Y ξ η (scale c z)=field n p X Y ξ η z:=by unfold field faceK;rw [transport_scale,transport_scale,coherentKernel_scale _ _ cn]
theorem field_diff(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor){z:Spinor}(nz:z≠(0,0)):DifferentiableAt ℝ (field n p X Y ξ η) z:=by
  have g(A:Frame):ContDiff ℝ ∞ (transport A):=by unfold transport;fun_prop
  exact ((CriticalConfiguration.all_kernel n p ξ η (transport_ne_zero X nz) (transport_ne_zero Y nz)).comp z ((g X).prodMk (g Y)).contDiffAt).differentiableAt (by simp)
theorem directional(n:ℕ)(p:ℝ)(X Y:Frame){z:Spinor}(nz:z≠(0,0))(ξ η w:Spinor):dK n p X Y z ξ η w=fderiv ℝ (field n p X Y ξ η) z w:=by
  have H:HasFDerivAt (field n p X Y ξ η) (fderiv ℝ (field n p X Y ξ η) z) (spinLine z w 0):=by rw [spinLine_zero];exact (field_diff n p X Y ξ η nz).hasFDerivAt
  exact (H.comp_hasDerivAt 0 (spinLine_hasDeriv z w)).deriv
theorem radial_null(n:ℕ)(p:ℝ)(X Y:Frame){z:Spinor}(nz:z≠(0,0))(ξ η:Spinor)(k:ℂ):
    fderiv ℝ (field n p X Y ξ η) z (scale k z)=0:=by
  rw [←directional n p X Y nz]
  have ne:∀ᶠ t:ℝ in 𝓝 0,1+(t:ℂ)*k≠0:=by
    have H:ContinuousAt (fun t:ℝ=>1+(t:ℂ)*k) 0:=by fun_prop
    exact H.eventually_ne (by simp)
  have ev:directionalWedge n p X Y z (scale k z) ξ η=ᶠ[𝓝 0] fun _=>field n p X Y ξ η z:=by
    filter_upwards [ne] with t h
    have s:spinLine z (scale k z) t=scale (1+(t:ℂ)*k) z:=by apply Prod.ext <;>simp [spinLine,scale] <;>ring
    change field _ _ _ _ _ _ _=_;rw [s,field_scale _ _ _ _ _ _ _ h]
  simpa only [dK,ev.deriv_eq,deriv_const']
theorem scale_spinLine(c:ℂ)(z w:Spinor)(v:ℝ):spinLine (scale c z) (scale c w) v=scale c (spinLine z w v):=by apply Prod.ext <;>simp [spinLine,scale] <;>ring
theorem scale_dir(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η z w:Spinor){c:ℂ}(cn:c≠0):
    dK n p X Y (scale c z) ξ η (scale c w)=dK n p X Y z ξ η w:=by
  have e:directionalWedge n p X Y (scale c z) (scale c w) ξ η=directionalWedge n p X Y z w ξ η:=by
    funext v;change field n p X Y ξ η (spinLine _ _ v)=field n p X Y ξ η (spinLine z w v)
    rw [scale_spinLine,field_scale _ _ _ _ _ _ _ cn]
  unfold dK;rw [e]
theorem derivative_affine(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor)(u k:ℂ):
    dK n p X Y (unitRay (chart u)) ξ η (scale k (antipode (unitRay (chart u))))=
      (sizeSq (chart u):ℂ)*dK n p X Y (chart u) ξ η (0,k):=by
  let s:ℝ:=(Real.sqrt (sizeSq (chart u)))⁻¹
  have sp:0<s:=inv_pos.mpr (Real.sqrt_pos.mpr (sizeSq_pos (chart_ne u)))
  have w:scale k (antipode (unitRay (chart u)))=scale s (scale k (antipode (chart u))):=by
    apply Prod.ext <;>simp [unitRay,s,scale,antipode] <;>ring
  rw [w];change dK _ _ _ _ (scale s (chart u)) _ _ (scale s _) = _
  rw [scale_dir _ _ _ _ _ _ _ _ (ofReal_ne_zero.mpr sp.ne'),directional _ _ _ _ (chart_ne _),directional _ _ _ _ (chart_ne _)]
  have vec:scale k (antipode (chart u))=scale (-k*conj u) (chart u)+ (sizeSq (chart u)) • ((0,k):Spinor):=by
    apply Prod.ext <;>simp [scale,antipode,chart,sizeSq,Complex.real_smul,normSq_eq_conj_mul_self] <;>ring
  rw [vec,map_add,radial_null _ _ _ _ (chart_ne _) _ _ _,map_smul,zero_add];rfl
#print axioms radial_null
#print axioms derivative_affine
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
