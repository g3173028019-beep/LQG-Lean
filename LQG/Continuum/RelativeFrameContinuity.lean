import LQG.Continuum.OrientedFullFrameLaw
/-! Actual noncompact CP¹ matrix coefficient continuous in its relative
Lorentz frame. Local domination uses the determinant distortion estimate;
a fixed-frame majorant is not silently reused after the frame varies. -/
noncomputable section
open MeasureTheory Complex Filter Matrix Finset
open scoped ComplexConjugate Topology
namespace LQG.Continuum.HanPolar
open LQG.Kinematics LQG.SpinFoam.Edge LQG.SpinFoam LQG.SpinFoam.LightlikePort LQG.SpinFoam.Magnetic LQG.SpinFoam.Laplace BoostRadial
theorem move_spinor (z:Spinor): Continuous (fun G:Frame=>transport G z):=by
  have c (i j:Fin 2):Continuous (fun G:Frame=>conj (G.val i j)):=continuous_conj.comp (continuous_entry i j)
  exact (((c 0 0).mul_const _).add ((c 1 0).mul_const _)).prodMk (((c 0 1).mul_const _).add ((c 1 1).mul_const _))
theorem size_cont:Continuous sizeSq:=(continuous_normSq.comp continuous_fst).add (continuous_normSq.comp continuous_snd)
theorem distortion_cont:Continuous distortion:=(size_cont.comp (move_spinor _)).add (size_cont.comp (move_spinor _))
theorem density_frame_cont (γ:ℝ)(n:ℕ)(ξ η:Spinor)(u:ℂ):
 Continuous (fun G:Frame=>chartDensity γ n 1 G ξ η u):=by
  let a:=transport (1:Frame) (chart u)
  let b(G:Frame):=transport G (chart u)
  have pa:0<sizeSq a:=sizeSq_pos (transport_ne_zero _ (chart_ne _))
  have pb(G:Frame):0<sizeSq (b G):=sizeSq_pos (transport_ne_zero _ (chart_ne _))
  have cb:Continuous b:=move_spinor _
  have hB:Continuous (fun G=>sizeSq (b G)):=size_cont.comp cb
  have hAB:Continuous (fun G=>sizeSq a*sizeSq (b G)):=continuous_const.mul hB
  have hn(G:Frame):sizeSq a*sizeSq (b G)≠0:=(mul_pos pa (pb G)).ne'
  have d:Continuous (fun G:Frame=>exp (↑((γ*((n:ℝ)/2))*Real.log (sizeSq (b G)/sizeSq a))*I)):=
    continuous_exp.comp ((continuous_ofReal.comp (continuous_const.mul ((hB.div_const _).log (fun G=>(div_pos (pb G) pa).ne')))).mul_const _)
  have hh:Continuous (fun G:Frame=>herm (antipode η) (b G)):=by unfold herm;exact (continuous_const.mul cb.fst).add (continuous_const.mul cb.snd)
  have den:Continuous (fun G:Frame=>(↑(Real.sqrt (sizeSq a*sizeSq (b G))):ℂ)):=continuous_ofReal.comp (Real.continuous_sqrt.comp hAB)
  have ang:Continuous (fun G:Frame=>angular a (b G) ξ η):=(continuous_const.mul hh).div den
    (fun G=>by exact_mod_cast (Real.sqrt_pos.mpr (mul_pos pa (pb G))).ne')
  exact (d.mul (ang.pow n)).div (continuous_ofReal.comp hAB) (fun G=>by exact_mod_cast hn G)
theorem chart_envelope_integrable:Integrable (fun u:ℂ=>((1+‖u‖^2)^2)⁻¹):=by
  have h:Integrable (fun u:ℂ=>(1+‖u‖^2)^(-(4:ℝ)/2)):=integrable_rpow_neg_one_add_norm_sq (by norm_num)
  convert h using 1;ext u;rw [show -(4:ℝ)/2= -(2:ℝ) by norm_num,Real.rpow_neg (by positivity)];norm_num
theorem coefficient_cont (γ:ℝ)(n:ℕ){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1):
 Continuous (fun G:Frame=>physicalFace γ n 1 G ξ η):=by
  have I:Continuous (fun G:Frame=>∫u:ℂ,chartDensity γ n 1 G ξ η u):=by
    apply continuous_iff_continuousAt.mpr;intro G
    let B:=distortion 1*distortion G+1
    have bound:∀ᶠ Y in 𝓝 G,distortion 1*distortion Y<B:=
      ((continuous_const.mul distortion_cont : Continuous (fun Y:Frame=>distortion 1*distortion Y)).continuousAt).eventually_lt (g:=fun _=>B) continuousAt_const (by change distortion 1*distortion G<distortion 1*distortion G+1;linarith)
    apply continuousAt_of_dominated (bound:=fun u:ℂ=>B*((1+‖u‖^2)^2)⁻¹)
    · exact Eventually.of_forall fun Y=>(chartDensity_measurable γ n 1 Y ξ η).aestronglyMeasurable
    · filter_upwards [bound] with Y hY;exact Eventually.of_forall (fun u=>(chartDensity_bound γ n 1 Y hx hy u).trans
       (mul_le_mul_of_nonneg_right hY.le (by positivity)))
    · exact chart_envelope_integrable.const_mul B
    · exact Eventually.of_forall (fun u=>(density_frame_cont γ n ξ η u).continuousAt)
  exact continuous_const.mul I
theorem operator_cont (g:ℝ)(n:ℕ)(i j:MagIx n):Continuous (fun G:Frame=>operator g n G i j):=by
  unfold operator extract;apply continuous_finsetSum;intro u _
  exact continuous_const.mul ((coefficient_cont _ _ (ray_unit u.1) (reverse_is_unit (ray_unit u.2))).div_const _)
theorem physical_entry_cont (g:ℝ)(n:ℕ)(i j:MagIx n):Continuous (fun G:Frame=>phi g n G i j):=(operator_cont (-g) n i j).comp continuous_inv
#print axioms coefficient_cont
#print axioms physical_entry_cont
end LQG.Continuum.HanPolar
