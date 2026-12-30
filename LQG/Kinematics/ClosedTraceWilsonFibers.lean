import LQG.Kinematics.CommonGroupWilsonSectors
/-! Actual closed Gauss-Hilbert Wilson subspaces graded by their
embedded, unparametrized spatial traces. The gradient/anchor chart is
irrelevant: these closed fibers are mutually orthogonal and covariant
under the full germ spatial group. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.TraceSpace
open PL Set Filter MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
abbrev G:=↥GermDiff.spatial
abbrev V:=SpinChart.fixed
abbrev U:=GermDiff.gauss
theorem U_mul (F K:G) (v:V):U F (U K v)=U (F*K) v:=Subtype.ext (GermDiff.U_mul F K v.val)
theorem U_one (v:V):U 1 v=v:=Subtype.ext (GermDiff.U_one v.val)
structure Shape where points:Set Point
instance:MulAction G Shape where
  smul F s:=⟨F.val '' s.points⟩
  one_smul s:=by cases s with | mk m=>exact congrArg Shape.mk (Set.image_id m)
  mul_smul F K s:=by cases s with | mk m=>exact congrArg Shape.mk (Set.image_image F.val K.val m).symm
structure Loop where
  mesh:List Piece
  root:Point
  closed:Runs mesh root root
  simple:Separated mesh
  spin:ℕ
  positive:spin≠0
def initial (w:Loop):Shape:=⟨trace w.mesh⟩
def ket (w:Loop):V:=loopState w.closed w.spin
def atoms (m:Shape):Set V:={x|∃(w:Loop) (F:G),F•initial w=m ∧ x=U F (ket w)}
def fiber (m:Shape):Submodule ℂ V:=(Submodule.span ℂ (atoms m)).topologicalClosure
theorem atom_in (w:Loop) (F:G):U F (ket w)∈fiber (F•initial w):=
  (Submodule.span ℂ _).le_topologicalClosure (Submodule.subset_span ⟨w,F,rfl,rfl⟩)
theorem perpendicular {n m:Shape} (ne:n≠m) {x y:V} (hx:x∈fiber n) (hy:y∈fiber m):inner ℂ x y=0:=by
  have singles {x y:V} (a:x∈atoms n) (b:y∈atoms m):inner ℂ x y=0:=by
    obtain ⟨u,F,rfl,rfl⟩:=a;obtain ⟨v,K,rfl,rfl⟩:=b
    exact distinct_traces F K u.closed v.closed u.simple v.simple u.positive v.positive (fun e=>ne (congrArg Shape.mk e))
  have one {q:V} (hq:q∈atoms n):inner ℂ q y=0:=by
    have inc:Submodule.span ℂ (atoms m)≤(innerSL ℂ q).ker:=Submodule.span_le.mpr (fun _ h=>singles hq h)
    exact (Submodule.topologicalClosure_minimal _ inc (innerSL ℂ q).isClosed_ker) hy
  have inc:Submodule.span ℂ (atoms n)≤(innerSL ℂ y).ker:=Submodule.span_le.mpr (fun _ h=>inner_eq_zero_symm.mp (one h))
  exact inner_eq_zero_symm.mp ((Submodule.topologicalClosure_minimal _ inc (innerSL ℂ y).isClosed_ker) hx)
theorem moves (F:G) {s:Shape} {v:V} (h:v∈fiber s):U F v∈fiber (F•s):=by
  let K:Submodule ℂ V:=(fiber (F•s)).comap (U F).toLinearMap
  have cl:IsClosed (K:Set V):=(Submodule.isClosed_topologicalClosure _).preimage (U F).continuous
  have inc:Submodule.span ℂ (atoms s)≤K:=by
    apply Submodule.span_le.mpr;rintro _ ⟨w,B,rfl,rfl⟩
    change U F (U B (ket w))∈fiber (F•(B•initial w))
    rw [U_mul,←mul_smul];exact atom_in w (F*B)
  exact (Submodule.topologicalClosure_minimal _ inc cl) h
#print axioms atom_in
#print axioms perpendicular
#print axioms moves
end LQG.Kinematics.Graph.Curved.Atlas.Cut.TraceSpace
