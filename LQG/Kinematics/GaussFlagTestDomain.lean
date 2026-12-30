import LQG.Kinematics.FlagPolynomialBridge
import LQG.Kinematics.FlagSpinDiffeomorphism
import LQG.Kinematics.CurvedSpinNetwork
/-! Every actual finite embedded spin network, with arbitrary valence
and intertwiners, has a finite expansion in the independent flag basis.
Thus the reduced test domain below is dense in the genuine Gauss space,
not just in a larger Hilbert space of independent auxiliary frames. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.FlagPW
open PL MeasureTheory Spin
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
variable (B:Finset Edge)
def beginFlag (e:SpinChart.Idx B):Inc:=(track (SpinChart.edge B e),initial (SpinChart.edge B e))
def endFlag (e:SpinChart.Idx B):Inc:=(track (SpinChart.edge B e),terminal (SpinChart.edge B e))
def atoms:Finset Inc:=Finset.univ.image (beginFlag B) ∪ Finset.univ.image (endFlag B)
def leftSite (e:SpinChart.Idx B):atoms B:=⟨_,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)⟩
def rightSite (e:SpinChart.Idx B):atoms B:=⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)⟩
theorem observed_chart (s:SpinChart.Idx B→Label):
    test (SpinChart.pull B (embed (PW.graphCoefficient _ s)))=
      pull (atoms B) (embed (products (leftSite B) (rightSite B) s)):=by
  let J:=atoms B
  let t:=products (leftSite B) (rightSite B) s
  let v:=embed (PW.graphCoefficient _ s)
  let M:=(SpinChart.flat_law B).comp observe_law
  have a:=Lp.coeFn_compMeasurePreserving (SpinChart.pull B v) observe_law
  have b:=observe_law.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v (SpinChart.flat_law B))
  have c:=M.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar _) (PW.graphCoefficient _ s))
  have d:=Lp.coeFn_compMeasurePreserving (embed t) (finite_law J)
  have e:=(finite_law J).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar J) t)
  apply Lp.ext;filter_upwards [a,b,c,d,e] with w ha hb hc hd he
  refine ha.trans (hb.trans (hc.trans (Eq.trans ?_ (he.symm.trans hd.symm))))
  change (∏i,Spin.coefficient (s i) (observe w (SpinChart.edge B i)))=(∏i,relativeCoeff (leftSite B i) (rightSite B i) (s i)) (restrict J w)
  rw [ContinuousMap.prod_apply];rfl
theorem mode_finite (s:SpinChart.Idx B→Label):test (SpinChart.pull B (PW.state _ s))∈magnetic:=by
  rw [PW.state,map_smul,map_smul,observed_chart]
  exact magnetic.smul_mem _ (polynomial_pull _ (products_in _ _ _))
def gaussTest:Submodule ℂ SpinChart.fixed:=
  magnetic.comap (test.toLinearMap.comp SpinChart.fixed.subtype)
theorem net_in (k:SpinChart.Nets):SpinChart.net k∈gaussTest:=by
  obtain ⟨b,⟨n,i⟩⟩:=k
  let Γ:=SpinChart.graph b
  let M:Submodule ℂ Γ.gaussSpace:=magnetic.comap (test.toLinearMap.comp ((SpinChart.pull b).toLinearMap.comp Γ.gaussSpace.subtype))
  have inc:Spin.Block.sector Γ n≤M:=by
    apply Submodule.span_le.mpr;rintro _ ⟨p,rfl⟩
    change test (SpinChart.pull b (Spin.Block.projected Γ n p).val)∈magnetic
    rw [Spin.Block.projected_expansion,map_sum,map_sum]
    apply magnetic.sum_mem;intro q _
    rw [map_smul,map_smul];exact magnetic.smul_mem _ (mode_finite b _)
  exact inc ((Spin.Block.frame Γ n i).property)
theorem gauss_dense:gaussTest.topologicalClosure=⊤:=by
  have h:Submodule.span ℂ (Set.range SpinChart.net)≤gaussTest:=Submodule.span_le.mpr (by rintro _ ⟨s,rfl⟩;exact net_in s)
  exact top_unique (SpinChart.gauss_networks_total ▸ Submodule.topologicalClosure_mono h)
theorem spatial_stable (F:Symmetry.G) {v:SpinChart.fixed} (h:v∈gaussTest):Symmetry.fixedUnitary F v∈gaussTest:=by
  change test (Symmetry.U F v.val)∈magnetic;rw [test_equivariant]
  have inc:magnetic ≤ magnetic.comap (bankU F).toLinearMap:=by
    apply Submodule.span_le.mpr;rintro _ ⟨s,rfl⟩;change bankU F (basis s)∈magnetic
    rw [permutation];exact Submodule.subset_span ⟨_,rfl⟩
  exact inc h
#print axioms observed_chart
#print axioms net_in
#print axioms gauss_dense
#print axioms spatial_stable
end LQG.Kinematics.Graph.Curved.Atlas.FlagPW

