import LQG.Kinematics.FlatCylinderDomain
import LQG.Kinematics.PinnedIntertwinerBasis
/-! The domain of the common spatial pullback and flat distribution is
dense in the actual AL Hilbert space and in the true Gauss Hilbert
space, including all intertwiners at arbitrary lattice valence. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory Spin
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
theorem finite_graph_rep (J:Finset Pin.Flag) (f:C(J→SU2,ℂ)):
    HasRep (Pin.cylinder J (embed f)) (f ∘ Pin.restrict J):=by
  refine ⟨f.continuous.comp (continuous_pi (fun i:J=>continuous_apply i.val)),⟨J,?_⟩,?_⟩
  · intro z w eq;exact congrArg f (funext (fun i:J=>eq i.val i.property))
  · rw [Pin.view_chart]
    exact (Lp.coeFn_compMeasurePreserving (embed f) (Pin.restriction J)).trans
      ((Pin.restriction J).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar J) f))
theorem mode_test (J:Finset Pin.Flag) (n:J→ℕ) (p:Spin.Indices n):Pin.cylinder J (Block.mode n p)∈tests:=by
  let v:=Block.labels n p
  change Pin.cylinder J (PW.scale J v • embed (PW.graphCoefficient J v))∈tests
  rw [map_smul];exact tests.smul_mem _ ⟨_,finite_graph_rep ..⟩
theorem dense_kinematic:tests.topologicalClosure=⊤:=by
  apply tests.topologicalClosure_eq_top_iff.mpr;apply bot_unique;intro u hu
  exact Pin.detects u (fun n p=>(tests.mem_orthogonal u).mp hu _ (mode_test n.support _ p))
def gaussTests:Submodule ℂ SpinChart.fixed:=tests.comap SpinChart.fixed.subtype
theorem all_intertwiners (k:Pin.LabelG):Pin.ket k∈gaussTests:=by
  let J:=k.1.support;let n:=Pin.levels k.1;let Γ:=Pin.graph J
  let S:=gaussTests.comap (Pin.embedG J).toLinearMap
  have inc:Block.sector Γ n≤S:=by
    apply Submodule.span_le.mpr;rintro _ ⟨p,rfl⟩
    change Pin.cylinder J (Block.projected Γ n p).val∈tests
    rw [Block.projected_expansion,map_sum];apply tests.sum_mem;intro q _
    rw [map_smul];exact tests.smul_mem _ (mode_test J n q)
  exact inc (Block.frame Γ n k.2).property
theorem dense_gauss:gaussTests.topologicalClosure=⊤:=by
  apply top_unique;rw [←Pin.total];apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr;rintro _ ⟨k,rfl⟩;exact all_intertwiners k
def unGauss:gaussTests→ₗ[ℂ]tests where
  toFun v:=⟨v.val.val,v.property⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def physicalFlat:gaussTests→ₗ[ℂ]ℂ:=flat.comp unGauss
def spatialTest (F:spatial):gaussTests→ₗ[ℂ]gaussTests where
  toFun v:=⟨gauss F v.val,(testUnit F (unGauss v)).property⟩
  map_add' a b:=Subtype.ext (map_add (gauss F) a.val b.val)
  map_smul' c a:=Subtype.ext (map_smul (gauss F) c a.val)
theorem flat_gauss_spatial (F:spatial) (v:gaussTests):physicalFlat (spatialTest F v)=physicalFlat v:=flat_invariant F (unGauss v)
#print axioms dense_kinematic
#print axioms all_intertwiners
#print axioms dense_gauss
#print axioms flat_gauss_spatial
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
