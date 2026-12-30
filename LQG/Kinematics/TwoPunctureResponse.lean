import LQG.Kinematics.TwoWilsonCuts
import LQG.Kinematics.MagneticBornLaw
/-! For one genuine closed spin-J triangle with both spatial punctures
active, the Weyl characteristic factors into two normalized SU(2)
characters. The factors reflect actual independent Haar parallel transport,
not an assumed independence of the two flux readings. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Probe
open MeasureTheory Wilson Spin SpinAxis Spatial LQG.Continuum.MatrixClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000 in
theorem trace_orbit (j:ℕ) (h k:SU2) :
    (∫x:SU2,character j (h*(x*k*x⁻¹)) ∂H)=character j h*character j k/(j+1:ℂ) := by
  let F(x:SU2):=D j (h*(x*k*x⁻¹))
  have co:Continuous F := (Dc j).comp (continuous_const.mul ((continuous_id.mul continuous_const).mul continuous_id.inv))
  have tr:(∫x:SU2,(F x).trace ∂H)=(Spin.mean F).trace:=by
    simp only [mean,Matrix.trace,Matrix.diag,Matrix.of_apply]
    exact integral_finsetSum _ (fun i _=>((co.matrix_elem i i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
  change (∫x:SU2,(F x).trace ∂H)=_
  rw [tr]
  have T:Spin.mean F=(character j k/(j+1:ℂ)) • D j h:=by
    rw [orbit_mean,←scalar_character];rfl
  rw [T,Matrix.trace_smul]
  change (character j k/(j+1:ℂ))*character j h=_
  ring
def twoKernel (j:ℕ) (h k:SU2) (g:SU2×SU2):=character j ((h*(g.1*k*g.1⁻¹))*g.2)*star (character j g.2)
theorem twoKernel_cont (j:ℕ) (h k:SU2) : Continuous (twoKernel j h k) := by
  apply Continuous.mul _ ((character_continuous j).comp continuous_snd).star
  exact (character_continuous j).comp ((continuous_const.mul ((continuous_fst.mul continuous_const).mul continuous_fst.inv)).mul continuous_snd)
theorem two_harmonic (j:ℕ) (h k:SU2) :
    (∫g,twoKernel j h k g ∂H.prod H)=(character j h/(j+1:ℂ))*(character j k/(j+1:ℂ)) := by
  rw [integral_prod _ ((twoKernel_cont j h k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  change (∫x:SU2,∫y:SU2,character j ((h*(x*k*x⁻¹))*y)*star (character j y) ∂H ∂H)=_
  simp_rw [kernel];rw [integral_div,trace_orbit];ring
theorem response_two (z:ℝ) (j:ℕ) (h:Fields) :
    inner ℂ (wave z j) (U wall h (wave z j))=(character j (h (p₀ z))/(j+1:ℂ))*(character j ((h (p₂ z))⁻¹)/(j+1:ℂ)) := by
  let F:=twoKernel j (h (p₀ z)) (h (p₂ z))⁻¹
  have m:=arc_law z
  have map:=integral_map m.measurable.aemeasurable ((twoKernel_cont j (h (p₀ z)) (h (p₂ z))⁻¹).aestronglyMeasurable (μ:=law.map (arcLoop z)))
  rw [m.map_eq] at map
  rw [L2.inner_def,←two_harmonic]
  calc _=∫c,F (arcLoop z c) ∂law:=by
         apply integral_congr_ae
         filter_upwards [wave_ae z j,Lp.coeFn_compMeasurePreserving (wave z j) (flux_haar wall h),
           (flux_haar wall h).quasiMeasurePreserving.ae_eq_comp (wave_ae z j),two_inserts_ae z h] with c w u v e
         change inner ℂ (wave z j c) (Lp.compMeasurePreserving _ _ (wave z j) c)=_
         rw [w,u,v];simp only [Function.comp_apply,e,RCLike.inner_apply,F,twoKernel,arcLoop,mul_assoc];rfl
       _=_:=map.symm

theorem independent_sign_law (n:Plane) (d:Point→Direction) (a:Point→ℝ) (S:Set Point) (v:fixedSpace) :
    Born.measure n d (Reflection.signProfile S a) v.val=Born.measure n d a v.val := by
  apply Measure.ext_of_charFun;funext t;rw [Born.born_character,Born.born_character];exact Reflection.signed_moment n d a S v v t
#print axioms response_two
#print axioms independent_sign_law
end LQG.Kinematics.Graph.PL.Surface.Probe
