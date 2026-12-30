import LQG.Continuum.HanPolarClosedSeparation
/-! Finite-volume concentration in the independent variables of the
physical polar action: original compact links, not right-frame variables.
This also applies to the absolute link marginal once all positive boosts
are integrated out. It does not apply to the modulus of a signed marginal. -/
noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal Topology
namespace LQG.Continuum.Pocket
open CubeStar HanPolar BoostRadial BoostJet CenterResidue LQG.Kinematics.Graph
variable {V:Type*}[Fintype V][AddCommGroup V]
def jointOff (δ:Axis→V)(g:ℝ)(p:V×Plane)(c:ℝ):Set (Both V):={Y | |polarRows δ g p.1 p.2 Y 0| ≤ c}
theorem jointOff_meas (δ:Axis→V)(g:ℝ)(p:V×Plane)(c:ℝ):MeasurableSet (jointOff δ g p c):=by
  unfold jointOff;apply measurableSet_le (polarRows_cont δ g p.1 p.2 0).abs.measurable measurable_const
theorem costs_agree (δ:Axis→V)(t g:ℝ)(m:ℕ){F:Set (CubeStar.Field V)}{J:Set (Both V)}
 (hf:MeasurableSet F)(hj:MeasurableSet J)(e:∀Z,toFrames Z∈F ↔ toPolar δ Z∈J):
 absProbability δ t g m F=polarProb δ t g m J:=by
  unfold absProbability tailMass polarProb
  rw [geometric_transport δ (3*m+1) (t^3/4) g hf hj e,polar_absolute]
theorem polar_subset {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m){A B:Set (Both V)}(h:A⊆B):
 polarProb δ t g m A ≤ polarProb δ t g m B:=by
  unfold polarProb
  apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
  apply ENNReal.toReal_mono _ (lintegral_mono_set h)
  exact ((lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)).trans_lt (source_mass_finite δ (by omega:3 ≤ 3*m+1) (band_switch ht).1 g)).ne
theorem outside_physical_vacua {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){E:Set (Both V)}
 (cl:IsClosed E)(D:Disjoint E (physicalCenters δ)):
 ∃B r:ℝ,0 ≤ B ∧ 0<r ∧ r<1 ∧ ∀m:ℕ,1 ≤ m→polarProb δ t g m E ≤ B*r^m:=by
  obtain ⟨c,c1,h⟩:=physical_closed_loss (g:=g) cl D
  let F(p:V×Plane):=offPeak δ g p c
  let J(p:V×Plane):=jointOff δ g p c
  have eq(m:ℕ):absProbability δ t g m (⋃p,F p)=polarProb δ t g m (⋃p,J p):=by
    apply costs_agree δ t g m (MeasurableSet.iUnion (fun p=>off_meas δ g p c))
      (MeasurableSet.iUnion (fun p=>jointOff_meas δ g p c))
    intro Z;simp only [mem_iUnion];apply exists_congr;intro p
    change |rows δ g p.1 p.2 (toFrames Z) 0| ≤ c ↔ |polarRows δ g p.1 p.2 (toPolar δ Z) 0| ≤ c
    rw [drawing_rows]
  have sub:E⊆⋃p,J p:=by intro Y y;obtain ⟨p,e⟩:=h Y y;exact mem_iUnion.mpr ⟨p,e⟩
  obtain ⟨B,r,b,r0,r1,H⟩:=finite_geometric_cover ht δ g F (Subset.refl _) (fun p=>peaked_condensation ht δ g p c1)
  exact ⟨B,r,b,r0,r1,fun m hm=>(polar_subset ht δ g hm sub).trans ((eq m).symm.le.trans (H m hm))⟩
def centeredLinks (δ:Axis→V):Set (Links V):={U|∀v d,squareHol δ v d U=1 ∨ squareHol δ v d U=Lightlike.SU2.negOne}
theorem link_marginal {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){E:Set (Links V)}(e:IsClosed E)(d:Disjoint E (centeredLinks δ)):
 ∃B r:ℝ,0 ≤ B ∧ 0<r ∧ r<1 ∧ ∀m:ℕ,1 ≤ m→polarProb δ t g m (Prod.snd ⁻¹' E) ≤ B*r^m:=by
  apply outside_physical_vacua ht δ g (e.preimage continuous_snd)
  exact Set.disjoint_left.mpr (fun Y h p=>Set.disjoint_left.mp d h p.2)
#print axioms outside_physical_vacua
#print axioms link_marginal
end LQG.Continuum.Pocket
