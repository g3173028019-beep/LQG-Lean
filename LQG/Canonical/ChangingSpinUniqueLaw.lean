import LQG.Canonical.ChangingSpinMassInversion
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval
theorem same_response(g:ℝ)(μ ν:Measure ℝ)(a:Stieltjes g μ)(b:Stieltjes g ν)(c r:ℝ)(hr:0<r):
    (∫t,poisson c r t ∂μ)=∫t,poisson c r t ∂ν:=by
  obtain ⟨u,hu,eu⟩:=a c r hr;obtain ⟨v,hv,ev⟩:=b c r hr
  have e:u=v:=tendsto_nhds_unique (principal_resolvent g c r hr _ _ hu) (principal_resolvent g c r hr _ _ hv)
  rw [←eu,←ev,e]
theorem bare_law_unique(g:ℝ)(μ ν:Measure ℝ)[IsFiniteMeasure μ][IsFiniteMeasure ν](hμ:Stieltjes g μ)(hν:Stieltjes g ν):μ=ν:=by
  apply Real.measure_ext_Ioo_rat;intro a b
  by_cases lt:(a:ℝ)<(b:ℝ)
  · have x:=measured_band μ (bare_ac g μ hμ) a b lt
    have y:=measured_band ν (bare_ac g ν hν) a b lt
    have eq(n:ℕ):(∫c in (a:ℝ)..(b:ℝ),∫t,poisson c (LQG.Phenomenology.DensityInversion.height n) t ∂μ)=∫c in (a:ℝ)..(b:ℝ),∫t,poisson c (LQG.Phenomenology.DensityInversion.height n) t ∂ν:=by
      apply intervalIntegral.integral_congr;intro c _;exact same_response g μ ν hμ hν c _ (LQG.Phenomenology.DensityInversion.height_pos n)
    have mass:=tendsto_nhds_unique (x.congr' (Eventually.of_forall eq)) y
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact mul_right_cancel₀ Real.pi_ne_zero mass
  · simp [Set.Ioo_eq_empty_of_le (le_of_not_gt lt)]
theorem cutoff_laws_converge(g:ℝ)(μ:ProbabilityMeasure ℝ)(hμ:Stieltjes g μ):Tendsto (depthLaw g) atTop (𝓝 μ):=by
  apply Filter.tendsto_of_subseq_tendsto;intro ns hn
  obtain ⟨l,_,hnl⟩:=Filter.strictMono_subseq_of_tendsto_atTop hn
  have cp:=isCompact_closure_of_isTightMeasureSet (tight_depth g)
  obtain ⟨ν,_,k,hk,h⟩:=cp.tendsto_subseq (x:=fun n=>depthLaw g (ns (l n))) (fun n=>subset_closure (Set.mem_range_self _))
  have hs:StrictMono ((ns ∘ l) ∘ k):=hnl.comp hk
  have law:Stieltjes g ν:=depth_cluster_stieltjes g ν hs h
  have eq:ν=μ:=ProbabilityMeasure.toMeasure_injective (bare_law_unique g ν μ law hμ)
  refine ⟨l ∘ k,?_⟩;rwa [←eq]
theorem unique_physical(g:ℝ):∃! μ:ProbabilityMeasure ℝ, Stieltjes g μ:=by
  obtain ⟨μ,h,_⟩:=physical_bare_law g;exact ⟨μ,h,fun ν hv=>ProbabilityMeasure.toMeasure_injective (bare_law_unique g ν μ hv h)⟩
#print axioms bare_law_unique
#print axioms cutoff_laws_converge
#print axioms unique_physical
end
end LQG.Canonical.ChangingSpinTree
