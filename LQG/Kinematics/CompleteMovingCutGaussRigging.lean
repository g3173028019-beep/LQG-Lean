import LQG.Kinematics.EmbeddedGaussAdjoint
import LQG.Kinematics.TrivialSpinEdgeRemoval
import LQG.Kinematics.MultivalentSpatialRigging
import LQG.Kinematics.JointGaussCylinderCore
/-! No missing multivalent graph subspace: actual finite embedded,
nonzero-spin, vertex-Haar projected networks span densely in the entire
Gauss Hilbert space of the mixed analytic AL theory. This proves that
the moving-cut stabilizer/coset rigging has a faithful dense *Gauss*
test domain, rather than only a Wilson or finite-chart subsector. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Mesh
open PL Set Filter MeasureTheory Spin
open scoped InnerProductSpace DirectSum
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
theorem pinned (J:Finset Pin.Flag) (A:C(J→SU2,ℂ)):
    Pin.cylinder J (embed A)=(forFlags J).pull (embed (A.comp (rebuild J))):=by
  rw [Grid.pull_continuous];apply Pin.view.injective
  change Pin.view _=Pin.view (Pin.lift (Network.wave _ _));rw [Pin.view_lift];apply Lp.ext
  filter_upwards [(GermDiff.finite_graph_rep J A).2.2,Network.val_wave (forFlags J).path (A.comp (rebuild J))] with z l r
  exact l.trans ((congrArg A (cofinal J z).symm).trans r.symm)
theorem Grid.no_adjoint (M:Grid) (y:SpinChart.fixed)
    (none:∀b:Network.Net,inner ℂ (Network.vec b) y=0):M.adj y.val=0:=by
  let v:=M.adj y.val
  have inv:v∈M.graph.gaussSpace:=M.invariant y
  have raw (n:M.Atom→ℕ) (p:Spin.Indices n):inner ℂ (embed (Spin.net n p)) v=0:=by
    have eq:=M.graph.gaussSpace.inner_starProjection_left_eq_right (embed (Spin.net n p)) v
    rw [M.graph.gauss_projector_toLp,Submodule.starProjection_eq_self_iff.mpr inv] at eq
    calc _=inner ℂ (embed (M.graph.gaussMean (Spin.net n p))) v:=eq.symm
         _=inner ℂ (M.pull (embed (M.graph.gaussMean (Spin.net n p)))) y.val:=M.pair ..
         _=0:=by rw [M.pull_continuous];change inner ℂ (Network.projected M.graph M.site M.path M.runs n p) y=0
                 rw [Network.pruned_ket _ _ _ _ _ _ M.embedded];exact none _
  have h (s:M.Atom→Spin.Label):inner ℂ (PW.state _ s) v=0:=by
    obtain ⟨n,p,eq⟩:=Block.every_mode s;rw [eq]
    change inner ℂ (PW.scale _ _ • embed (Spin.net n p)) v=0
    rw [inner_smul_left,raw,mul_zero]
  have pp:=PW.parseval _ v;simp only [h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,tsum_zero] at pp
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero pp.symm)
theorem detect_all (y:SpinChart.fixed) (none:∀b:Network.Net,inner ℂ (Network.vec b) y=0):y=0:=by
  apply Subtype.ext;apply Pin.detects;intro n p
  let s:=Block.labels (Pin.levels n) p
  change inner ℂ (Pin.cylinder n.support (PW.scale _ s • embed (PW.graphCoefficient _ s))) y.val=0
  rw [map_smul,inner_smul_left,pinned,←Grid.pair,Grid.no_adjoint _ y none,inner_zero_right,mul_zero]
theorem all_embedded:(Submodule.span ℂ (Set.range Network.vec)).topologicalClosure=⊤:=by
  letI:CompleteSpace SpinChart.fixed:=SpinChart.fixed_closed.completeSpace_coe
  apply Submodule.topologicalClosure_eq_top_iff.mpr;apply bot_unique;intro y h
  exact detect_all y (fun b=>((Submodule.span ℂ (Set.range Network.vec)).mem_orthogonal y).mp h _ (Submodule.subset_span ⟨b,rfl⟩))
theorem full_test_domain:(LinearMap.range Graded.networks.embed).topologicalClosure=⊤:=by
  apply top_unique;rw [←all_embedded];apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr;rintro _ ⟨b,rfl⟩
  let s:=Network.label b
  have membership:Network.vec b∈Network.fibre s:=by simpa only [one_smul,TraceSpace.U_one] using Network.atom_in b 1
  refine ⟨Graded.networks.basis s ⟨Network.vec b,membership⟩,?_⟩;exact DirectSum.toModule_lof ..
#print axioms pinned
#print axioms detect_all
#print axioms full_test_domain
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Mesh
