import LQG.Continuum.BoostJetKernel
/-! Differentiation under the unbounded radial magnetic integral. Uniform
control follows from compactness of the angular coordinate, not an
assumption about vanishing tails. A bound is imposed on the explicit
integrable beta weight, independent of r in the local rapidity interval. -/
noncomputable section
open Real Set Complex Filter MeasureTheory
open scoped Topology
namespace LQG.Continuum.BoostJet
theorem continuity_jets (n:ℕ) (rho:ℝ):
    Continuous (fun x:ℝ×Polar=>K n rho x.1 x.2) ∧
    Continuous (fun x:ℝ×Polar=>K1 n rho x.1 x.2) ∧
    Continuous (fun x:ℝ×Polar=>K2 n rho x.1 x.2):=by
  have cA:Continuous (fun x:ℝ×Polar=>A x.1 x.2):=(Real.continuous_cosh.comp continuous_fst).add ((continuous_subtype_val.comp continuous_snd).mul (Real.continuous_sinh.comp continuous_fst))
  have cB:Continuous (fun x:ℝ×Polar=>B x.1 x.2):=(Real.continuous_sinh.comp continuous_fst).add ((continuous_subtype_val.comp continuous_snd).mul (Real.continuous_cosh.comp continuous_fst))
  have negp:Continuous (fun x:ℝ×Polar=>(-x.1,x.2)):=continuous_fst.neg.prodMk continuous_snd
  have cH:Continuous (fun x:ℝ×Polar=>H x.1 x.2):=cB.div cA (fun x=>(apos _ _).ne')
  have cL:Continuous (fun x:ℝ×Polar=>Real.log (A x.1 x.2)):=cA.log (fun x=>(apos _ _).ne')
  have Lm:Continuous (fun x:ℝ×Polar=>Real.log (A (-x.1) x.2)):=by simpa only [Function.comp_def] using cL.comp negp
  have Hm:Continuous (fun x:ℝ×Polar=>H (-x.1) x.2):=by simpa only [Function.comp_def] using cH.comp negp
  have e:Continuous (fun x:ℝ×Polar=>E n rho x.1 x.2):=(continuous_const.mul (Complex.continuous_ofReal.comp cL)).add (continuous_const.mul (Complex.continuous_ofReal.comp Lm))
  have k:Continuous (fun x:ℝ×Polar=>K n rho x.1 x.2):=Complex.continuous_exp.comp e
  have d:Continuous (fun x:ℝ×Polar=>D n rho x.1 x.2):=(continuous_const.mul (Complex.continuous_ofReal.comp cH)).sub (continuous_const.mul (Complex.continuous_ofReal.comp Hm))
  have t:Continuous (fun x:ℝ×Polar=>T n rho x.1 x.2):=(continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub (cH.pow 2)))).add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub (Hm.pow 2))))
  exact ⟨k,d.mul k,(t.add (d.pow 2)).mul k⟩

private theorem finite_bound {G:ℝ×Polar→ℂ} (h:Continuous G) (a:ℝ):∃C:ℝ,
    ∀r∈Icc (a-1) (a+1),∀u:Polar,‖G (r,u)‖≤C:=by
  obtain ⟨C,hC⟩:=((isCompact_Icc (α:=ℝ)).prod (isCompact_univ (X:=Polar))).bddAbove_image h.norm.continuousOn
  exact ⟨C,fun r hr u=>hC ⟨(r,u),⟨hr,mem_univ _⟩,rfl⟩⟩

theorem weighted_diff {X:Type*} [MeasurableSpace X] {μ:Measure X} (w:X→ℝ) (hw:Integrable w μ)
    (v:X→Polar) (hv:Measurable v) {Q J:ℝ×Polar→ℂ} (cq:Continuous Q) (cj:Continuous J)
    (h:∀r u,HasDerivAt (fun a=>Q (a,u)) (J (r,u)) r) (a:ℝ):
    HasDerivAt (fun r=>∫x,(w x:ℂ)*Q (r,v x) ∂μ) (∫x,(w x:ℂ)*J (a,v x) ∂μ) a:=by
  obtain ⟨C,hC⟩:=finite_bound cq a
  obtain ⟨D,hD⟩:=finite_bound cj a
  let bb:=fun x=>‖w x‖*D
  have bm:Integrable bb μ:=hw.norm.mul_const _
  have meas (S:ℝ×Polar→ℂ) (cs:Continuous S) (r:ℝ):AEStronglyMeasurable (fun x=>(w x:ℂ)*S (r,v x)) μ:=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable).mul
      (cs.measurable.comp (measurable_const.prodMk hv)).aestronglyMeasurable
  have ia:Integrable (fun x=>(w x:ℂ)*Q (a,v x)) μ:=(hw.norm.mul_const C).mono' (meas Q cq a) (Eventually.of_forall (fun x=>by
    rw [norm_mul,Complex.norm_real];exact mul_le_mul_of_nonneg_left (hC a ⟨by linarith,by linarith⟩ _) (norm_nonneg _)))
  have ne:Icc (a-1) (a+1) ∈ 𝓝 a:=Icc_mem_nhds (by linarith) (by linarith)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound:=bb) (F':=fun r x=>(w x:ℂ)*J (r,v x)) ne
    (Eventually.of_forall (fun r=>meas Q cq r)) ia (meas J cj a) ?_ bm ?_).2
  · apply Eventually.of_forall;intro x r hr;rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hD r hr _) (norm_nonneg _)
  · exact Eventually.of_forall (fun x r _=>(h r (v x)).const_mul (w x:ℂ))
#print axioms weighted_diff
end LQG.Continuum.BoostJet
