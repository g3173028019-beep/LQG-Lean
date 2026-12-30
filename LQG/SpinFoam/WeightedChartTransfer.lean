import LQG.SpinFoam.PhysicalAngularCurrent
import LQG.SpinFoam.LiftedDensityDerivative
import LQG.SpinFoam.ProjectiveBochnerAtlas

/-! Actual constants and angular derivatives on the genuine Lebesgue
chart. The entire boost-dependent prefactor is placed back in the
inverse squared transported lengths, not hidden in the decay constant. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Matrix GroupHessian KernelIBP Set
open scoped ContDiff
noncomputable section
theorem smooth_param(X Y:Frame):ContDiff ℝ ∞ (Aparam X Y):=by
  have ch:ContDiff ℝ ∞ chart:=contDiff_const.prodMk contDiff_id
  have a(G:Frame):ContDiff ℝ ∞ (fun u=>transport G (chart u)):=by
    have T:ContDiff ℝ ∞ (transport G):=by unfold transport;fun_prop
    exact T.comp ch
  have size:ContDiff ℝ ∞ sizeSq:=(normSqS.comp contDiff_fst).add (normSqS.comp contDiff_snd)
  have mg(G:Frame):ContDiff ℝ ∞ (fun u=>mag (transport G (chart u))):=(size.comp (a G)).sqrt (fun u=>(sizeSq_pos (transport_ne_zero G (chart_ne u))).ne')
  have ur(G:Frame):ContDiff ℝ ∞ (fun u=>unitRay (transport G (chart u))):=smScale (smLift ((mg G).inv (fun u=>(mag_pos (transport_ne_zero G (chart_ne u))).ne'))) (a G)
  unfold Aparam make
  apply ContDiff.prodMk contDiff_const;apply ContDiff.prodMk
  · apply contDiff_pi.mpr;intro i;fin_cases i
    · exact ch
    · exact ur X
    · exact ur Y
  · apply contDiff_pi.mpr;intro i;fin_cases i
    · exact (mg X).div_const _
    · exact (mg Y).div_const _
def constantMass(X Y:Frame):ℝ:=(‖entries X‖*‖entries Y‖)⁻¹^2
theorem const_pos(X Y:Frame):0<constantMass X Y:=sq_pos_of_pos (inv_pos.mpr (mul_pos (norm_pos_iff.mpr (entries_nz X)) (norm_pos_iff.mpr (entries_nz Y))))
theorem restore_density(X Y:Frame)(u:ℂ):constantMass X Y*rho (Aparam X Y u)=invFaceDensity X Y (chart u):=by
  let a:=mag (transport X (chart u));let b:=mag (transport Y (chart u));let A:=‖entries X‖;let B:=‖entries Y‖
  have an:a≠0:=(mag_pos (transport_ne_zero X (chart_ne u))).ne';have bn:b≠0:=(mag_pos (transport_ne_zero Y (chart_ne u))).ne'
  have An:A≠0:=norm_ne_zero_iff.mpr (entries_nz X);have Bn:B≠0:=norm_ne_zero_iff.mpr (entries_nz Y)
  have sq(G:Frame):sizeSq (transport G (chart u))=mag (transport G (chart u))^2:=(Real.sq_sqrt (sizeSq_nonneg _)).symm
  unfold invFaceDensity;rw [sq X,sq Y]
  change (A*B)⁻¹^2*((a/A)*(b/B))⁻¹^2=(a^2*b^2)⁻¹
  field_simp
theorem radiusP(X Y:Frame)(u:ℂ):0<radius (Aparam X Y u):=mul_pos (rlen_pos X (chart_ne u)) (rlen_pos Y (chart_ne u))
theorem smooth_radius(X Y:Frame):ContDiff ℝ ∞ (fun u=>radius (Aparam X Y u)):=((smLen 0).mul (smLen 1)).comp (smooth_param X Y)
theorem smooth_rho(X Y:Frame):ContDiff ℝ ∞ (fun u=>rho (Aparam X Y u)):=((smooth_radius X Y).inv (fun u=>(radiusP X Y u).ne')).pow 2
def amplitude(X Y:Frame)(F:V→ℂ)(u:ℂ):ℂ:=(rho (Aparam X Y u):ℂ)*F (Aparam X Y u)
def flow(X Y:Frame)(U F:V→ℂ)(u:ℂ):ℂ:=current U F (Aparam X Y u)
theorem amplitude_smooth(X Y:Frame){F:V→ℂ}(sf:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (amplitude X Y F):=(smLift (smooth_rho X Y)).mul (sf.comp (smooth_param X Y))
theorem flow_smooth(X Y:Frame){U F:V→ℂ}(su:ContDiff ℝ ∞ U)(sf:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (flow X Y U F):=(smLift ((smooth_radius X Y).inv (fun u=>(radiusP X Y u).ne'))).mul ((su.mul sf).comp (smooth_param X Y))
theorem actual_div(X Y:Frame){U F:V→ℂ}(su:ContDiff ℝ ∞ U)(sf:ContDiff ℝ ∞ F)(v u:ℂ):
    dir (flow X Y U F) v u=amplitude X Y (adjoint (up v) U F) u:=by
  rw [coord_dir (flow_smooth X Y su sf)]
  have nz(G:Frame):pull (N G) (chart u)≠(0,0):=by
    rw [pull_real G (chart_ne u)];exact scaled_nonzero (unitRay_norm (transport_ne_zero G (chart_ne u))) (rlen_pos G (chart_ne u))
  have H:=(current_derivative (N X) (N Y) (up v) (nz X) (nz Y) su sf).deriv
  have eq:(fun t:ℝ=>flow X Y U F (u+(t:ℂ)*v))=fun t:ℝ=>current U F (draw (N X) (N Y) (spinLine (chart u) (up v) t)):=by
    funext t;rw [←affine_line,normalized_draw X Y (chart_ne _)];rfl
  rw [eq,H,normalized_draw X Y (chart_ne u)];rfl
#print axioms restore_density
#print axioms actual_div
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
