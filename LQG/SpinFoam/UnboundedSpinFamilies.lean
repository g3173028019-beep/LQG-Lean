import LQG.SpinFoam.ArbitraryHaarFace
import LQG.SpinFoam.MovingPolarizations
import LQG.SpinFoam.UncutHaarSpinLimit

/-! A dimension-free, uniform vanishing-at-infinity statement for the
physical coherent 4-simplex. One spin on *any* chosen face may escape; the
remaining spins, coherent directions, and real γ can be arbitrary functions
of the sequence index. Absolute decay is in the full Haar group integral. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Filter Finset LightlikePort Laplace Edge
open scoped Topology BigOperators
noncomputable section

def mass (γ:ℝ)(D:Boundary):ℝ:=∫G,‖∏e,propagator γ D G e‖ ∂gaugeHaar

theorem common_domination (D E:Boundary)(G:Fin 4→Frame):dominating D G=dominating E G:=by
  simp only [dominating,norm_prod]
  apply congrArg (_ * ·)
  apply prod_congr rfl;intro f _
  rw [←groupFace_fixed,←groupFace_fixed,zero_face_modulus _ _ _ _ rfl,zero_face_modulus _ _ _ _ rfl]

theorem polarization_sequence_decay (γ:ℕ→ℝ)(D:ℕ→Boundary)(e:Face)
    (hn:Tendsto (fun m=> (D m).twoSpin e) atTop atTop){a b:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)
    (la:Tendsto (fun m=>(D m).source e) atTop (𝓝 a))(lb:Tendsto (fun m=>(D m).sink e) atTop (𝓝 b)):
    Tendsto (fun m:ℕ=>mass (γ m) (D m)) atTop (𝓝 0) :=by
  let F(m:ℕ)(G:Fin 4→Frame):=∏f,propagator (γ m) (D m) G f
  have M(m:ℕ):AEStronglyMeasurable (fun G=>‖F m G‖) gaugeHaar:=
    (Finset.measurable_prod univ (fun f _=>propagator_measurable (γ m) (D m) f)).norm.aestronglyMeasurable
  have B(m:ℕ):∀ᵐ G ∂gaugeHaar,‖‖F m G‖‖ ≤ dominating (D 0) G:=Eventually.of_forall fun G=>by
    rw [Real.norm_of_nonneg (norm_nonneg _),←common_domination (D m) (D 0)]
    simpa only [F,HaarFrameDensity,scaledBoundary,mul_one] using gauge_density_bound (γ m) (D m) 1 G
  have Z:∀ᵐ G ∂gaugeHaar,Tendsto (fun m=>‖F m G‖) atTop (𝓝 0):=by
    filter_upwards [arbitrary_face_generic ha hb e] with G hG
    have L:=moving_face_decay (fixLast G e.1.1) (fixLast G e.1.2) (fun m=>(D m).source_norm e) (fun m=>(D m).sink_norm e) la lb hG γ _ hn
    have S(m:ℕ):‖F m G‖ ≤ ‖propagator (γ m) (D m) G e‖:=by
      simp only [F,norm_prod]
      simpa only [prod_singleton] using prod_le_prod_of_subset_of_le_one₀ (f:=fun f=>‖propagator (γ m) (D m) G f‖)
        (subset_univ {e}) (fun _ _=>norm_nonneg _) (fun f _ _=>spin_dimension_cancels ..)
    apply squeeze_zero (fun m=>norm_nonneg _) S
    simpa only [physicalFace,propagator,weightedFace,integral_const_mul,norm_zero] using L.norm
  simpa only [mass,F,integral_zero] using tendsto_integral_of_dominated_convergence (μ:=gaugeHaar) (dominating (D 0)) M (dominating_integrable _) B Z

theorem any_spin_escapes (γ:ℕ→ℝ)(D:ℕ→Boundary)(e:Face)(hn:Tendsto (fun m=>(D m).twoSpin e) atTop atTop):
    Tendsto (fun m:ℕ=>mass (γ m) (D m)) atTop (𝓝 0) :=by
  apply tendsto_of_subseq_tendsto
  intro σ hs
  let w(m:ℕ):SU2compact×SU2compact:=(lift ((D (σ m)).source e) ((D (σ m)).source_norm e),lift ((D (σ m)).sink e) ((D (σ m)).sink_norm e))
  obtain ⟨p,τ,hτ,ht⟩:=CompactSpace.tendsto_subseq w
  refine ⟨τ,?_⟩
  apply polarization_sequence_decay (fun m=>γ (σ (τ m))) (fun m=>D (σ (τ m))) e ((hn.comp hs).comp hτ.tendsto_atTop) (ray_unit p.1) (ray_unit p.2)
  · have hh: Tendsto (fun m=>ray ((w (τ m)).1)) atTop (𝓝 (ray p.1)):=
      (ray_cont.tendsto p.1).comp (continuous_fst.continuousAt.tendsto.comp ht)
    simpa only [w,ray_lift] using hh
  · have hh: Tendsto (fun m=>ray ((w (τ m)).2)) atTop (𝓝 (ray p.2)):=
      (ray_cont.tendsto p.2).comp (continuous_snd.continuousAt.tendsto.comp ht)
    simpa only [w,ray_lift] using hh

#print axioms polarization_sequence_decay
#print axioms any_spin_escapes
end
end LQG.SpinFoam.Magnetic
