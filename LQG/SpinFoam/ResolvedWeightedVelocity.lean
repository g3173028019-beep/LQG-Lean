import LQG.SpinFoam.ResolvedPhysicalDerivative

/-! The angular vector field s t ∂ on a resolved coherent wedge lifts
without any inverse transported length in its coefficients. Its relative
divergence against the true two projective denominator factors is also
regular. This is the piece missing from a bare first-gradient estimate:
higher integrations by parts must not introduce boost-condition-number
losses. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix
noncomputable section
def tang(a α:Spinor):Spinor:=α-scale (herm a α).re a
theorem leg_derivative{a:Spinor}(ua:sizeSq a=1){s:ℝ}(sp:0<s)(α:Spinor):
    HasDerivAt (fun v=>unitRay (spinLine (scale s a) α v)) (scale (s:ℂ)⁻¹ (tang a α)) 0:=by
  have F1:HasDerivAt (fun v=>(spinLine (scale s a) α v).1) α.1 0:=by
    simpa [spinLine] using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const α.1).const_add (scale s a).1
  have F2:HasDerivAt (fun v=>(spinLine (scale s a) α v).2) α.2 0:=by
    simpa [spinLine] using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const α.2).const_add (scale s a).2
  have L:=normalized_leg (h:=a.1) ua sp α _ F1 (by simp [scale])
  have R:=normalized_leg (h:=a.2) ua sp α _ F2 (by simp [scale])
  have h:=L.prodMk R
  simpa only [unitRay,tang,scale,Prod.fst_sub,Prod.snd_sub,ofReal_inv,div_eq_inv_mul,mul_comm a.1,mul_comm a.2] using h
theorem mag_derivative{a:Spinor}(ua:sizeSq a=1){s:ℝ}(sp:0<s)(α:Spinor):
    HasDerivAt (fun v=>mag (spinLine (scale s a) α v)) (herm a α).re 0:=by
  have H:=sqrt_size_tangent α (scaled_nonzero ua sp)
  rw [length_scale ua sp,scaled_cov ua sp,div_ofReal_re] at H
  have h:s*((herm a α).re/s)=(herm a α).re:=by field_simp
  rwa [h] at H
theorem weighted_leg{a:Spinor}(ua:sizeSq a=1){s:ℝ}(sp:0<s)(t:ℝ)(α:Spinor):
    HasDerivAt (fun v=>unitRay (spinLine (scale s a) α (s*t*v))) (scale t (tang a α)) 0:=by
  have lin:HasDerivAt (fun v:ℝ=>s*t*v) (s*t) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul (s*t)
  have H:HasDerivAt (fun v=>unitRay (spinLine (scale s a) α v)) (scale (s:ℂ)⁻¹ (tang a α)) (s*t*0):=by simpa using leg_derivative ua sp α
  apply (H.scomp 0 lin).congr_deriv
  apply Prod.ext <;>simp [scale,Complex.real_smul,sp.ne',←mul_assoc,mul_comm s] <;>field_simp <;>ring

/-- Divergence numerator of s t V for dμ=dσ/(s t)² where V preserves dσ. -/
theorem relative_divergence{S T:ℝ→ℝ}{s t ds dt:ℝ}(hs:HasDerivAt S ds 0)(ht:HasDerivAt T dt 0)(h0:S 0=s)(k0:T 0=t)(sp:0<s)(tp:0<t):
    deriv (fun v=>(S v*T v)*(S v*T v)⁻¹^2) 0 / ((s*t)⁻¹^2)= -(t*ds+s*dt):=by
  have L:=hs.mul ht;rw [h0,k0] at L
  have nz:S 0*T 0≠0:=by rw [h0,k0];exact mul_ne_zero sp.ne' tp.ne'
  have eq:(fun v=>(S v*T v)*(S v*T v)⁻¹^2)=(fun v=>(S v*T v)⁻¹):=by
    funext u;by_cases h:S u*T u=0
    · simp [h]
    · field_simp
  rw [eq]
  have H:=L.inv nz
  change HasDerivAt (fun v=>(S v*T v)⁻¹) (-(ds*t+s*dt)/(S 0*T 0)^2) 0 at H
  rw [h0,k0] at H
  rw [H.deriv,inv_pow,div_inv_eq_mul];field_simp [sp.ne',tp.ne'] <;>ring
#print axioms weighted_leg
#print axioms relative_divergence
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
