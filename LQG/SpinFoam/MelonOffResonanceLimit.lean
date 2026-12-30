import LQG.SpinFoam.MelonAbelStateSum
import LQG.SpinFoam.MelonOffPoleBound
import LQG.SpinFoam.MelonResonantFace
/-! The actual q→1 limit exists after restricting only to a positive
distance from closed-face resonance. No compact restriction in boosts is
needed, and nonresonant terms are not set to zero. This localizes the
*possible divergence* of the genuine regulated melon near its resonant
loci; it is not a divergence power or a full undamped amplitude. -/
namespace LQG.SpinFoam.Melon
open Complex Finset MeasureTheory Set Filter
open scoped Topology
noncomputable section
def away (γ:ℝ)(A B:Boundary)(s:ℝ):Set Sample:={t|∀e:Internal,s≤‖1-cycle γ A B t e‖}
lemma away_meas (γ:ℝ)(A B:Boundary)(s:ℝ):MeasurableSet (away γ A B s):=by
  simp only [away,Set.setOf_forall];exact MeasurableSet.iInter (fun i=>measurableSet_le measurable_const (measurable_const.sub (cycle_meas γ A B i)).norm)
attribute [local irreducible] cycle pre extFactor pairMass₀
lemma integrated_meas(q γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ):Measurable (integrated q γ b A B ca cb):=by
  have h:Measurable resolvent:=by unfold resolvent numerator;fun_prop
  unfold integrated;exact (measurable_const.mul (ext_meas γ A B b)).mul (Finset.measurable_prod _ (fun i _=>h.comp (measurable_const.mul (cycle_meas γ A B i))))
lemma localized_regulator(γ s:ℝ)(hs:0<s)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ):
    Tendsto (fun q:ℝ=>∫t in away γ A B s,integrated q γ b A B ca cb t ∂μ)
      (𝓝[Set.Icc 0 1] 1) (𝓝 (∫t in away γ A B s,integrated 1 γ b A B ca cb t ∂μ)):=by
  let C:=120/(s/2)^6
  let R:=away γ A B s
  have Ms:=away_meas γ A B s
  have C0:0≤C:=by unfold C;positivity
  have major:Integrable (fun t:Sample=>(‖pre γ b ca cb‖*pairMass₀ t)*C^(Fintype.card Internal)) (μ.restrict R):=((pairMass_L1.const_mul _).mul_const _).restrict
  refine tendsto_integral_filter_of_dominated_convergence (μ:=μ.restrict R) (F:=fun q:ℝ=>integrated q γ b A B ca cb) _ (Eventually.of_forall (fun q=>(integrated_meas q γ b A B ca cb).aestronglyMeasurable)) ?_ major ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [ae_restrict_mem Ms] with t ht
    simp only [integrated,norm_mul,norm_prod]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (ext_bound γ A B b t) (norm_nonneg _)) _ (by positivity) (mul_nonneg (norm_nonneg _) (pairMass_pos _).le)
    calc _≤∏_i:Internal,C:=prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>resolvent_bound q s hq.1 hq.2 hs (cycle_le γ A B t i) (ht i))
         _=_:=by simp
  · filter_upwards [ae_restrict_mem Ms] with t ht
    have each(i:Internal):ContinuousAt (fun q:ℝ=>resolvent ((q:ℂ)*cycle γ A B t i)) 1:=by
      have zn:cycle γ A B t i≠1:=fun z=>by have h:=ht i;rw [z,sub_self,norm_zero] at h;linarith
      have r:ContinuousAt (fun q:ℝ=>(q:ℂ)*cycle γ A B t i) 1:=by fun_prop
      have h:ContinuousAt resolvent ((↑(1:ℝ):ℂ)*cycle γ A B t i):=by simpa only [ofReal_one,one_mul] using no_singularity zn
      exact ContinuousAt.comp (f:=fun q:ℝ=>(q:ℂ)*cycle γ A B t i) h r
    unfold integrated;exact tendsto_const_nhds.mul (tendsto_finsetProd univ (fun i _=>(each i).continuousWithinAt))
#print axioms localized_regulator
end
end LQG.SpinFoam.Melon
