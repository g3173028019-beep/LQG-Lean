import LQG.Continuum.HanClosedSeparation
import LQG.Continuum.HanPeakCenterCurvature
import LQG.Continuum.HanLocalToGlobalProbability
/-! Genuine finite-volume Laplace concentration on the **entire** compact,
center-curvature locus of the original noncompact spin-foam integral. Every
closed exceptional set outside this locus is exponentially suppressed,
even if it is unbounded. The result is for the normalized absolute source,
not the signed partition and not an infinite-volume / refinement theorem. -/
noncomputable section
open Set Finset Filter
open scoped Topology
namespace LQG.Continuum.Pocket
open CubeStar HanPolar CenterResidue LQG.Kinematics.Graph
variable {V:Type*}[Fintype V][AddCommGroup V]
def compactCenters (δ:Axis→V):Set (CubeStar.Field V):={X| ∃ W:RField V,X=asFrame W ∧
  ∀v d,squareHol δ v d (effective δ W)=1 ∨ squareHol δ v d (effective δ W)=Lightlike.SU2.negOne}
theorem outside_centers {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){E:Set (CubeStar.Field V)}
 (e:IsClosed E)(dis:Disjoint E (compactCenters δ)):
 ∃B r:ℝ,0 ≤ B ∧ 0<r ∧ r<1 ∧ ∀m:ℕ,1 ≤ m→absProbability δ t g m E ≤ B*r^m:=by
  have miss:∀X∈E,¬peaked δ g X:=fun X hx P=>Set.disjoint_left.mp dis hx ((exact_peak_locus δ g X).mp P)
  obtain ⟨c,c1,h⟩:=closed_loss e miss
  apply finite_geometric_cover ht δ g (offPeak δ g · c)
  · intro X hx;obtain ⟨p,q⟩:=h X hx;exact mem_iUnion.mpr ⟨p,q⟩
  · intro p;exact peaked_condensation ht δ g p c1
theorem all_center_neighborhoods {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){U:Set (CubeStar.Field V)}
 (hu:IsOpen U)(inc:compactCenters δ⊆U):
 Tendsto (fun m:ℕ=>absProbability δ t g m Uᶜ) atTop (𝓝 0):=by
  obtain ⟨B,r,_,rp,r1,q⟩:=outside_centers ht δ g hu.isClosed_compl (Set.disjoint_left.mpr (fun X hx k=>hx (inc k)))
  apply squeeze_zero' (Eventually.of_forall (fun m=>div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    ((eventually_ge_atTop 1).mono (fun m h=>q m h))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le r1).const_mul B
#print axioms outside_centers
#print axioms all_center_neighborhoods
end LQG.Continuum.Pocket
