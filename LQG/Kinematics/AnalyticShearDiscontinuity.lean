import LQG.Kinematics.AnalyticShearWilson
import LQG.Kinematics.TranslatedSpinLoops
/-! Images of one and the same actual triangle under the smooth analytic
ambient shear yield an orthonormal family of physical Wilson characters.
Hence no strongly continuous unitary implementation carrying this Wilson
state to its geometrically deformed states is possible. This obstruction
does not assume an implementation for every analytic diffeomorphism. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Shear
open MeasureTheory MeasureTheory.Measure PL
open scoped InnerProductSpace
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def atParam (s:ℝ) (a:Edge→SU2):SU2:=if h:s=0 then Wilson.face 0 (straightPart a) else loop a ⟨s,h⟩
theorem at0 (a:Edge→SU2):atParam 0 a=Wilson.face 0 (straightPart a):=by simp [atParam]
theorem at_ne {s:ℝ} (nz:s≠0) (a:Edge→SU2):atParam s a=loop a ⟨s,nz⟩:=by simp [atParam,nz]
theorem at_law (s:ℝ):MeasurePreserving (atParam s) Curved.law H:=by
  by_cases zero:s=0
  · subst s;rw [show atParam 0=Wilson.face 0 ∘ straightPart from funext at0];exact (Wilson.faceLaw 0).comp straight_law
  · rw [show atParam s=(fun a=>loop a ⟨s,zero⟩) from funext (at_ne zero)]
    simpa only [Function.comp_def] using measurePreserving_snd.comp (old_joint ⟨s,zero⟩)
theorem paired {s t:ℝ} (ne:s≠t):MeasurePreserving (fun a:Edge→SU2=>(atParam s a,atParam t a)) Curved.law (H.prod H):=by
  by_cases zs:s=0
  · subst s;have nz:t≠0:=Ne.symm ne
    simpa only [at0,at_ne nz] using old_new_pair ⟨t,nz⟩
  by_cases zt:t=0
  · subst t
    have mp:=measurePreserving_swap.comp (old_new_pair ⟨s,zs⟩)
    simpa only [at_ne zs,at0,Function.comp_def,Prod.swap] using mp
  let s':Nonzero:=⟨s,zs⟩;let t':Nonzero:=⟨t,zt⟩
  have diff:s'≠t':=fun e=>ne (congrArg Subtype.val e)
  have m:MeasurePreserving (fun z:Nonzero→SU2=>(z s',z t')) (Infinite.edgeLaw Nonzero) (H.prod H):=
    ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),infinitePi_map_eval_prod diff⟩
  simpa only [at_ne zs,at_ne zt,Function.comp_def,s',t'] using m.comp (measurePreserving_snd.comp joint)
def state (j:ℕ) (s:ℝ):Curved.Hilbert:=Lp.compMeasurePreserving _ (at_law s) (groupWave j)
theorem state_eq (j:ℕ) (s:ℝ):⇑(state j s)=ᵐ[Curved.law] fun a=>Spin.character j (atParam s a):=
  (Lp.coeFn_compMeasurePreserving _ (at_law s)).trans ((at_law s).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (letter j)))
theorem orthonormal (j:ℕ) (nz:j≠0):Orthonormal ℂ (state j):=by
  classical
  rw [orthonormal_iff_ite];intro s t;rw [L2.inner_def]
  let χ:=letter j
  have e:(∫a,inner ℂ (state j s a) (state j t a) ∂Curved.law)=∫a,χ (atParam t a)*star (χ (atParam s a)) ∂Curved.law:=by
    apply integral_congr_ae;filter_upwards [state_eq j s,state_eq j t] with a hs ht
    change state j s a=χ (atParam s a) at hs;change state j t a=χ (atParam t a) at ht
    rw [hs,ht];rfl
  rw [e]
  by_cases eq:s=t
  · subst t;rw [ite_eq_left rfl]
    have m:=integral_map (at_law s).measurable.aemeasurable ((χ.continuous.mul χ.continuous.star).aestronglyMeasurable (μ:=Curved.law.map (atParam s)))
    rw [(at_law s).map_eq] at m
    exact m.symm.trans (by simpa [χ,letter] using Spin.character_orthonormal j j)
  · rw [ite_eq_right eq];have m:=paired (Ne.symm eq)
    have f:Continuous (fun z:SU2×SU2=>χ z.1*star (χ z.2)):=(χ.continuous.comp continuous_fst).mul (χ.continuous.comp continuous_snd).star
    have h:=integral_map m.measurable.aemeasurable (f.aestronglyMeasurable (μ:=Curved.law.map (fun a=>(atParam t a,atParam s a))))
    rw [m.map_eq] at h
    rw [←h,integral_prod_mul (μ:=H) (ν:=H) (fun u=>χ u) (fun v=>star (χ v))]
    have zero:(∫u,χ u ∂H)=0:=by simpa [χ,letter,nz] using Spin.single_leg_selection j
    rw [zero,zero_mul]
theorem distance_sq (j:ℕ) (nz:j≠0) {s t:ℝ} (ne:s≠t):dist (state j s) (state j t)^2=2:=by
  have b:=orthonormal j nz
  rw [dist_eq_norm,norm_sub_sq (𝕜:=ℂ),b.norm_eq_one,b.norm_eq_one,orthonormal_iff_ite.mp b,ite_eq_right ne];norm_num
theorem discontinuous (j:ℕ) (nz:j≠0) (t:ℝ):¬ContinuousAt (state j) t:=by
  intro h
  obtain ⟨δ,pos,close⟩:=Metric.continuousAt_iff.mp h 1 zero_lt_one
  have ne:t+δ/2≠t:=by linarith
  have d:dist (t+δ/2) t<δ:=by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)];linarith
  have sm:=close d;have sq:=distance_sq j nz ne
  nlinarith [dist_nonneg (x:=state j (t+δ/2)) (y:=state j t)]
#print axioms paired
#print axioms orthonormal
#print axioms discontinuous
end LQG.Kinematics.Graph.Curved.Shear
