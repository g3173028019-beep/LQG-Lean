import LQG.Continuum.HanUniformPinnedRadius
import LQG.Continuum.HanPhysicalBoxTaggedPlaquette
import LQG.Continuum.HanPhysicalPolarConcentration
/-! In the original seven freely integrated boosts per site their true
rapidities vanish in tagged-site probability, uniformly in the spacetime
volume. This is not gauge fixing the polar distribution by assumption. -/
noncomputable section
open Set Finset Filter MeasureTheory
open scoped Topology
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket BoostRadial BoostJet CenterResidue PolarHaar LQG.SpinFoam
theorem physical_tagged_plaquette {t:ℝ}(ht:t∈band)(g:ℝ){c ε:ℝ}(c1:c<1)(ep:0<ε):
 ∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V)(v:V)(d:Plane),
 polarProb δ t g m (jointOff δ g (v,d) c)<ε:=by
  filter_upwards [tagged_uniform.{u} ht g c1 ep] with m a;intro V _ _ δ v d
  have h:=costs_agree δ t g m (off_meas δ g (v,d) c) (jointOff_meas δ g (v,d) c) (fun Z=>show |rows δ g v d (toFrames Z) 0| ≤ c ↔ |polarRows δ g v d (toPolar δ Z) 0| ≤ c by rw [drawing_rows])
  rw [←h];exact a V δ v d
theorem physical_tagged_boost {t:ℝ}(ht:t∈band)(g:ℝ){d ε:ℝ}(dp:0<d)(ep:0<ε):
 ∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V)(v:V)(i:Fin 7),
 polarProb δ t g m (bareAway v i d)<ε:=by
  obtain ⟨b,bp,H⟩:=pinned_radius_cover dp
  let c:=max (capR b) floorQ
  have c1:c<1:=max_lt (cap_strict bp.ne') (by norm_num [floorQ])
  filter_upwards [tagged_uniform.{u} ht g c1 (show 0<ε/25 by positivity),eventually_ge_atTop (1:ℕ)] with m bnd hm
  intro V _ _ δ v i
  let F(q:Plane×Fin 4):=offPeak δ g (v-siteStep δ q.1 q.2,q.1) c
  have sub:frameAway v i d ⊆ ⋃q,F q:=by
    intro X h;obtain ⟨⟨a,k⟩,r⟩:=H (X v) i h
    apply mem_iUnion.mpr;refine ⟨(a,k),rapidity_forces δ g _ k bp ?_⟩
    change b ≤ rDist ((G (X ((v-siteStep δ a k)+siteStep δ a k)) (corner a k))⁻¹)
    simpa only [sub_add_cancel] using r
  have eq:=costs_agree δ t g m (frameAway_closed v i d).measurableSet (bareAway_closed v i d).measurableSet
    (fun Z=>show d ≤ rDist (full (Z v i)) ↔ d ≤ |(Z v i).1.1| by rw [drawn_rapidity])
  rw [←eq]
  have main:absProbability δ t g m (frameAway v i d) ≤ ∑q:Plane×Fin 4,ε/25:=
    ((subset_probability ht δ g hm sub).trans (union_probability ht δ g hm F)).trans
      (Finset.sum_le_sum (fun q _=>(bnd V δ _ _).le))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at main
  norm_num at main;linarith
#print axioms physical_tagged_plaquette
#print axioms physical_tagged_boost
end LQG.Continuum.HanBulk
