import LQG.Kinematics.IntertwinerTraceSeparation
import LQG.Kinematics.ClosedTraceWilsonFibers
/-! Closed Gauss-intertwiner subspaces by genuine embedded support,
orthogonal under every pair of motions in the moving-cut group. Handles
arbitrary valence/spin and arbitrary linear combinations within each
space, not just a Wilson trace. No assertion of exhaustion by these
embedded test networks without a separate density/refinement proof. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
open PL Set Filter MeasureTheory Spin
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
abbrev G:=TraceSpace.G
abbrev Shape:=TraceSpace.Shape
theorem image_mesh {I:Type*} (P:G) (v:I→List Piece):shadow (fun i=>moved P (v i))=P.val '' shadow v:=by
  simp only [shadow,moved_trace,image_iUnion]
theorem relative_gap (S K:G) (A B:Set Point) (miss:¬S.val '' A⊆K.val '' B):¬A⊆(S⁻¹*K).val '' B:=by
  intro inc;apply miss;rintro _ ⟨x,h,rfl⟩;obtain ⟨y,hy,ey⟩:=inc h
  exact ⟨y,hy,(S.val.apply_symm_apply (K.val y)).symm.trans (congrArg S.val ey)⟩
theorem spatial_gap {E F V:Type*} [Fintype E] [Fintype F] [Fintype V] (S K:G)
    (Γ:Graph V E) (w:E→List Piece) (v:F→List Piece) (n:E→ℕ) (p:Spin.Indices n) (B:C(F→SU2,ℂ))
    (hw:Embedded w) (positive:∀i,n i≠0) (miss:¬S.val '' shadow w⊆K.val '' shadow v):
    inner ℂ (GermDiff.U K (ket v B)) (GermDiff.U S (ket w (Γ.gaussMean (Spin.net n p))))=0:=by
  rw [←(GermDiff.unit S⁻¹).inner_map_map]
  change inner ℂ (GermDiff.U S⁻¹ (GermDiff.U K _)) (GermDiff.U S⁻¹ (GermDiff.U S _))=0
  rw [GermDiff.U_mul,GermDiff.U_mul,inv_mul_cancel,GermDiff.U_one,carried]
  exact intertwiner_orthogonal Γ w _ n p B hw positive (by rw [image_mesh];exact relative_gap S K _ _ miss)
structure Net where
  ne:ℕ
  nv:ℕ
  Γ:Graph (Fin nv) (Fin ne)
  nodes:Fin nv→Point
  paths:Fin ne→List Piece
  runs:∀i,Runs (paths i) (nodes (Γ.source i)) (nodes (Γ.target i))
  geom:Embedded paths
  spin:Fin ne→ℕ
  positive:∀i,spin i≠0
  frame:Spin.Indices spin
def label (m:Net):Shape:=⟨shadow m.paths⟩
def vec (m:Net):SpinChart.fixed:=projected m.Γ m.nodes m.paths m.runs m.spin m.frame
theorem disjoint_support (S K:G) (a b:Net) (different:S•label a≠K•label b):
    inner ℂ (GermDiff.gauss S (vec a)) (GermDiff.gauss K (vec b))=0:=by
  have neq:S.val '' shadow a.paths≠K.val '' shadow b.paths:=fun h=>different (congrArg TraceSpace.Shape.mk h)
  by_cases h:S.val '' shadow a.paths⊆K.val '' shadow b.paths
  · exact spatial_gap K S b.Γ b.paths a.paths b.spin b.frame _ b.geom b.positive (fun p=>neq (h.antisymm p))
  · exact inner_eq_zero_symm.mp (spatial_gap S K a.Γ a.paths b.paths a.spin a.frame _ a.geom a.positive h)
def atoms (s:Shape):Set SpinChart.fixed:={x|∃(a:Net) (S:G),S•label a=s ∧ x=GermDiff.gauss S (vec a)}
def fibre (s:Shape):Submodule ℂ SpinChart.fixed:=(Submodule.span ℂ (atoms s)).topologicalClosure
theorem perpendicular {s t:Shape} (ne:s≠t) {x y:SpinChart.fixed} (hx:x∈fibre s) (hy:y∈fibre t):inner ℂ x y=0:=by
  have ab {x y:SpinChart.fixed} (ha:x∈atoms s) (hb:y∈atoms t):inner ℂ x y=0:=by
    obtain ⟨a,S,rfl,rfl⟩:=ha;obtain ⟨b,K,rfl,rfl⟩:=hb;exact disjoint_support S K a b ne
  have one {z:SpinChart.fixed} (hz:z∈atoms s):inner ℂ z y=0:=by
    have inc:Submodule.span ℂ (atoms t)≤(innerSL ℂ z).ker:=Submodule.span_le.mpr (fun _ hb=>ab hz hb)
    exact (Submodule.topologicalClosure_minimal _ inc (innerSL ℂ z).isClosed_ker) hy
  have inc:Submodule.span ℂ (atoms s)≤(innerSL ℂ y).ker:=Submodule.span_le.mpr (fun _ ha=>inner_eq_zero_symm.mp (one ha))
  exact inner_eq_zero_symm.mp ((Submodule.topologicalClosure_minimal _ inc (innerSL ℂ y).isClosed_ker) hx)
theorem atom_in (a:Net) (S:G):GermDiff.gauss S (vec a)∈fibre (S•label a):=
  (Submodule.span ℂ _).le_topologicalClosure (Submodule.subset_span ⟨a,S,rfl,rfl⟩)
theorem covariant (S:G) {s:Shape} {x:SpinChart.fixed} (hx:x∈fibre s):GermDiff.gauss S x∈fibre (S•s):=by
  let L:Submodule ℂ SpinChart.fixed:=(fibre (S•s)).comap (GermDiff.gauss S).toLinearMap
  have ic:Submodule.span ℂ (atoms s)≤L:=by
    apply Submodule.span_le.mpr;rintro _ ⟨a,K,rfl,rfl⟩
    change GermDiff.gauss S (GermDiff.gauss K (vec a))∈fibre (S•(K•label a))
    rw [TraceSpace.U_mul,←mul_smul];exact atom_in a (S*K)
  exact (Submodule.topologicalClosure_minimal _ ic ((Submodule.isClosed_topologicalClosure _).preimage (GermDiff.gauss S).continuous)) hx
#print axioms spatial_gap
#print axioms disjoint_support
#print axioms perpendicular
#print axioms covariant
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
