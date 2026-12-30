import LQG.Continuum.HanFullPeakConcentration
import LQG.Continuum.HanTransportGeometry
/-! Full, not relative, physical rapidities in Han's reinstated polar
variables. The angular compact fibers are unobservable at zero boost. The
concentration statement does not constrain their individual coordinates. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace LQG.Continuum.Pocket
open CubeStar HanPolar PolarHaar BoostRadial BoostJet CenterResidue LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort LQG.Kinematics.Graph
theorem group_rapidity_cont:Continuous rDist:=
 Real.continuousOn_arcosh.comp_continuous continuous_coshDist (fun u=>coshDist_at_least_one u)
theorem compact_rapidity (u:SU2):rDist (Edge.embed u)=0:=by
  have h:=coshDist_cartan u 1 0
  rw [cartan_bridge,cartan_zero,map_one,mul_one,mul_one] at h
  unfold rDist;rw [h,Real.arcosh_cosh (le_refl 0)]
theorem drawn_rapidity (z:DrawData):rDist (full z)=|z.1.1|:=by
  have e:full z=Edge.embed z.1.2*diagR z.1.1*Edge.embed (z.1.2⁻¹*z.2):=by
    simp [full,pos,boost,cartan_bridge,Edge.embed,mul_assoc]
  unfold rDist;rw [e,coshDist_cartan,←Real.cosh_abs,arcosh_cosh (abs_nonneg _)]
variable {V:Type*}[Fintype V][AddCommGroup V]
def frameAway (v:V)(i:Fin 7)(d:ℝ):Set (CubeStar.Field V):={X|d ≤ rDist (X v i)}
def bareAway (v:V)(i:Fin 7)(d:ℝ):Set (Both V):={Y|d ≤ |(Y.1 v i).1|}
theorem frameAway_closed (v:V)(i:Fin 7)(d:ℝ):IsClosed (frameAway v i d):=
 isClosed_le continuous_const (group_rapidity_cont.comp ((continuous_apply i).comp (continuous_apply v)))
theorem bareAway_closed (v:V)(i:Fin 7)(d:ℝ):IsClosed (bareAway v i d):=
 isClosed_le continuous_const (continuous_fst.comp ((continuous_apply i).comp ((continuous_apply v).comp continuous_fst))).abs
theorem polar_absolute (δ:Axis→V)(t g:ℝ)(m:ℕ):absMass δ t g m=∫⁻Y,‖model δ (3*m+1) (t^3/4) g Y‖ₑ ∂originalMeasure V:=
 microscopic_polar δ _ _ _ (f:=fun z:ℂ=>‖z‖ₑ) measurable_eNorm
def polarProb (δ:Axis→V)(t g:ℝ)(m:ℕ)(T:Set (Both V)):ℝ:=
 (∫⁻Y in T,‖model δ (3*m+1) (t^3/4) g Y‖ₑ ∂originalMeasure V).toReal/
 (∫⁻Y,‖model δ (3*m+1) (t^3/4) g Y‖ₑ ∂originalMeasure V).toReal
theorem polar_bare_cut {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(v:V)(i:Fin 7){d:ℝ}(dp:0<d):
 ∃B r:ℝ,0 ≤ B ∧ 0<r ∧ r<1 ∧ ∀m:ℕ,1 ≤ m→polarProb δ t g m (bareAway v i d) ≤ B*r^m:=by
  have dis:Disjoint (frameAway v i d) (compactCenters δ):=by
    apply Set.disjoint_left.mpr;intro X h q;obtain ⟨W,rfl,_⟩:=q
    change d ≤ rDist (Edge.embed (W v i)) at h;rw [compact_rapidity] at h;exact dp.not_ge h
  obtain ⟨B,r,b,r0,r1,Q⟩:=outside_centers ht δ g (frameAway_closed v i d) dis
  refine ⟨B,r,b,r0,r1,?_⟩;intro m hm
  have e:=geometric_transport δ (3*m+1) (t^3/4) g (frameAway_closed v i d).measurableSet (bareAway_closed v i d).measurableSet
    (fun Z=>show d ≤ rDist (full (Z v i)) ↔ d ≤ |(Z v i).1.1| by rw [drawn_rapidity])
  have C:=Q m hm
  unfold absProbability tailMass at C
  rw [e,polar_absolute] at C;exact C
#print axioms drawn_rapidity
#print axioms polar_bare_cut
end LQG.Continuum.Pocket
