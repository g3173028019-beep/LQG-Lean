import LQG.Kinematics.EmbeddedSpinNetworkKets
/-! If an embedded network has a piece of positive-spin edge absent
from a second graph, its true multivalent vertex-Haar projection
has zero overlap with *any* continuous observable on the latter.
Shared boundary vertices and partial sharing of edge transports
do not spoil the argument. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
open PL Set Filter MeasureTheory Spin
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
variable {E F V:Type*} [Fintype E] [Fintype F] [Fintype V]
def shadow {I:Type*}(w:I→List Piece):Set Point:=⋃i,trace (w i)
theorem shadow_closed (v:F→List Piece):IsClosed (shadow v):=isClosed_iUnion_of_finite (fun j=>(trace_compact (v j)).isClosed)
def Embedded (w:E→List Piece):Prop:=(∀i,Separated (w i)) ∧
  ∀i a e b,w i=a++e::b→∀q,Inside e q→∀k,k≠i→point e.c q∉trace (w k)
theorem private_edge (w:E→List Piece) (v:F→List Piece) (hw:Embedded w) (miss:¬shadow w⊆shadow v):
    ∃i,HasPrivate (w i) (remaining w i v):=by
  obtain ⟨x,hx,no⟩:=Set.not_subset.mp miss
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  obtain ⟨a,e,b,eq,q,inside,l,r,o⟩:=exposed (w i) (hw.1 i) (shadow_closed v) (fun sub=>no (sub hi))
  refine ⟨i,a,e,b,eq,q,inside,l,r,?_⟩
  rintro (k|k)
  · by_cases eq':k=i
    · simp [remaining,eq',trace_nil]
    · simpa only [remaining,Sum.elim_inl,if_neg eq'] using hw.2 i a e b eq q inside k eq'
  · exact fun h=>o (mem_iUnion.mpr ⟨k,h⟩)
def synth (w:E→List Piece):C(E→SU2,ℂ)→ₗ[ℂ]Hilbert where
  toFun:=ket w
  map_add' A B:=by
    change Pin.lift (wave w (A+B))=Pin.lift (wave w A)+Pin.lift (wave w B)
    rw [←map_add];apply congrArg Pin.lift;apply Lp.ext
    filter_upwards [val_wave w (A+B),Lp.coeFn_add (wave w A) (wave w B),val_wave w A,val_wave w B] with z l r h k
    rw [l,r];exact (congrArg₂ (·+·) h k).symm
  map_smul' t A:=by
    change Pin.lift (wave w (t•A))=t•Pin.lift (wave w A)
    rw [←map_smul];apply congrArg Pin.lift;apply Lp.ext
    filter_upwards [val_wave w (t•A),Lp.coeFn_smul t (wave w A),val_wave w A] with z h l r
    rw [h,l];exact (congrArg (t • ·) r).symm
theorem vertex_expansion (Γ:Graph V E) (w:E→List Piece) (n:E→ℕ) (p:Spin.Indices n):
    ket w (Γ.gaussMean (Spin.net n p))=
      ∑q:Spin.Indices n,(∏k,Spin.vertexProjectorEntry Γ n p q k)•ket w (Spin.net n q):=by
  have e:Γ.gaussMean (Spin.net n p)=∑q:Spin.Indices n,(∏k,Spin.vertexProjectorEntry Γ n p q k)•Spin.net n q:=by
    ext u;simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul];exact Spin.gauss_network Γ n p u
  change synth w _=_;rw [e,map_sum];simp only [map_smul];rfl
theorem intertwiner_orthogonal (Γ:Graph V E) (w:E→List Piece) (v:F→List Piece) (n:E→ℕ) (p:Spin.Indices n)
    (B:C(F→SU2,ℂ)) (hw:Embedded w) (positive:∀i,n i≠0) (miss:¬shadow w⊆shadow v):
    inner ℂ (ket v B) (ket w (Γ.gaussMean (Spin.net n p)))=0:=by
  obtain ⟨i,cut⟩:=private_edge w v hw miss
  rw [vertex_expansion,inner_sum];apply Finset.sum_eq_zero;intro j _
  rw [inner_smul_right,magnetic_missing w v i n j B cut (positive i),mul_zero]
#print axioms private_edge
#print axioms vertex_expansion
#print axioms intertwiner_orthogonal
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
