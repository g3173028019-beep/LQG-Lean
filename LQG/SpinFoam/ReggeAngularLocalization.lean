import LQG.SpinFoam.ReggeRayTube
import LQG.SpinFoam.IntegrableVertexTail

/-! The full complex projective face integral may be replaced near its
front critical frame by any smooth adapted cutoff equal to one on a
prescribed disk. The error is exponentially small in the physical spin,
uniformly in the opposite frame, with the original integrable radial
mass as envelope. This step commutes with no stationary-phase limit. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Set Metric GroupHessian LightlikePort Laplace
noncomputable section
theorem simult_left(P X Y:Frame)(n m:ℕ)(p:ℝ)(ξ η:Spinor)(z:Spinor):
    integrand n m p (P*X) (P*Y) ξ η z=integrand n m p X Y ξ η (transport P z):=by
  simp only [integrand,field,faceK,invFaceDensity,transport_mul_frame]
theorem all_change(P X Y:Frame)(n m:ℕ)(p:ℝ)(ξ η:Spinor):
    propag n m p (P*X) (P*Y) ξ η=propag n m p X Y ξ η:=by
  unfold propag;rw [LightlikePort.integral_mob (mirrorFrame P) (fun u=>integrand n m p X Y ξ η (chart u))]
  apply integral_congr_ae;filter_upwards [ae_den_ne_zero (mirrorFrame P)] with u h
  try dsimp only
  rw [simult_left,transported_chart_decomposition _ _ h,integrand_hom _ _ _ _ _ _ _ _ h]
theorem all_mass_left(P X Y:Frame):mass2 (P*X) (P*Y)=mass2 X Y:=by
  have e:(P*X)⁻¹*(P*Y)=X⁻¹*Y:=by group
  simp only [mass2,frame_pair_radial_mass,e]
theorem weight_int{b:ℂ→ℝ}(bc:Continuous b)(bound:∀x,0 ≤ b x ∧ b x ≤ 1)
    (n m:ℕ)(p:ℝ)(X Y:Frame){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1):
    Integrable (fun u=>(b u:ℂ)*integrand n m p X Y ξ η (chart u)):=by
  refine (frame_pair_integrable X Y).mono' (((Complex.continuous_ofReal.comp bc).mul (smooth_full n m p X Y ξ η).continuous).aestronglyMeasurable) ?_
  apply ae_of_all;intro u;try dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (bound u).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (bound u).2).trans (full_chart_envelope _ _ _ _ _ ux uy u)
theorem actual_face_window(F:Frame){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1){t:ℝ}(tp:0<t):
    ∃r:ℝ,0<r ∧ r<1 ∧ ∃U:Set Frame,IsOpen U ∧ F∈U ∧ ∀X∈U,∀Y:Frame,∀b:ℂ→ℝ,
    Continuous b→(∀u,0 ≤ b u ∧ b u ≤ 1)→(∀u,‖u‖<t→b u=1)→∀n m:ℕ,∀p:ℝ,
    let P:=(F*unitAxes ξ ux)⁻¹
    ‖propag (n+1) m p X Y ξ η-subchart b (n+1) m p (P*X) (P*Y) ξ η‖ ≤ r^m*mass2 X Y:=by
  obtain ⟨r,rp,ro,U,uo,fu,h⟩:=ray_tube_kernel F ux uy tp
  refine ⟨r,rp,ro,U,uo,fu,?_⟩
  intro X xu Y b bc bd on n m p;dsimp only
  let P:=(F*unitAxes ξ ux)⁻¹
  rw [←all_change P X Y,←all_mass_left P X Y];unfold propag subchart
  rw [←integral_sub (integrable_full _ _ _ _ _ ux uy) (weight_int bc bd _ _ _ _ _ ux uy),mass2,←integral_const_mul]
  refine norm_integral_le_of_norm_le ((frame_pair_integrable (P*X) (P*Y)).const_mul (r^m)) (ae_of_all _ ?_)
  intro u;try dsimp only
  rw [←one_sub_mul,←Complex.ofReal_one,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (bd u).2)]
  by_cases near:‖u‖<t
  · rw [on u near,sub_self,zero_mul];exact mul_nonneg (pow_nonneg rp.le _) (Magnetic.pairMass_positive _ _ _).le
  · have reduced:‖field (n+1) p (P*X) (P*Y) ξ η (chart u)‖ ≤ r:=by
      simpa only [field,faceK,transport_mul_frame] using h X xu Y u (le_of_not_gt near) n p
    have iden:invFaceDensity (P*X) (P*Y) (chart u)=pairMass (P*X) (P*Y) u:=by rw [pairMass,←frame_length_form,←frame_length_form];rfl
    apply (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(bd u).1]:1-b u ≤ 1)).trans
    rw [integrand,norm_mul,norm_pow,Complex.norm_real,iden,Real.norm_of_nonneg (Magnetic.pairMass_positive _ _ _).le]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) reduced m) (Magnetic.pairMass_positive _ _ _).le
#print axioms all_change
#print axioms actual_face_window
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
