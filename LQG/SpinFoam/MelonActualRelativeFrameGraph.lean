import LQG.SpinFoam.MelonJointParabolicStratum
import LQG.SpinFoam.MelonPhysicalTransportStrata
import Mathlib.Tactic.Group

/-! Relate the full relative-frame graph to the actual eight Lorentz
frames of the two-vertex EPRL integral. The orientation reverses at
the conjugate-transpose transport action. The exact positive trace-2
joint Jordan stratum of the six-face graph is therefore a common
unipotent basis stratum, not six independently variable Jordan
eigenlines. Mixed-sign trace strata are deliberately left separate. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

abbrev InternalNode := {i:Tet // i<4}
def firstNode (e : Internal) : InternalNode :=
  ⟨e.1.1.1,e.1.2.trans e.2⟩
def lastNode (e : Internal) : InternalNode :=
  ⟨e.1.1.2,e.2⟩
def rootNode : InternalNode := ⟨0,by decide⟩

def nodeDifference (x : XY) (i : InternalNode) : Frame :=
  fixLast x.1.1 i.1 * (fixLast x.2.1 i.1)⁻¹

def normalizedNodeDifference (x : XY) (i : InternalNode) : Frame :=
  nodeDifference x i * (nodeDifference x rootNode)⁻¹

lemma normalized_node_root (x : XY) : normalizedNodeDifference x rootNode=1 := by
  simp [normalizedNodeDifference]

lemma relative_edge_from_nodes (x : XY) (e : Internal) :
    relativeFaceHolonomy x e =
      normalizedNodeDifference x (firstNode e) * (normalizedNodeDifference x (lastNode e))⁻¹ := by
  unfold relativeFaceHolonomy normalizedNodeDifference nodeDifference firstNode lastNode
  dsimp only
  group

theorem actual_triangle_holonomy (x : XY) (i j k : InternalNode) :
    (normalizedNodeDifference x i*(normalizedNodeDifference x j)⁻¹)*
      (normalizedNodeDifference x j*(normalizedNodeDifference x k)⁻¹)*
      (normalizedNodeDifference x k*(normalizedNodeDifference x i)⁻¹)=1 := by group

lemma closed_matrix_product_reverse (A B : Frame) :
    closedMatrix (A*B)=ClosedTransport.matMul (closedMatrix B) (closedMatrix A) := by
  apply ClosedTransport.mat_ext <;>
    simp [closedMatrix,ClosedTransport.matMul,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two,map_add,map_mul] <;> ring

lemma closed_matrix_identity : closedMatrix (1:Frame)=ClosedTransport.matId := by
  apply ClosedTransport.mat_ext <;>
    simp [closedMatrix,ClosedTransport.matId,ClosedTransport.scalarMat]

lemma closed_matrix_inverse (A : Frame) :
    closedMatrix A⁻¹=ClosedTransport.adjugate (closedMatrix A) := by
  let M:=closedMatrix A
  let N:=closedMatrix A⁻¹
  have H := closed_matrix_product_reverse A A⁻¹
  rw [mul_inv_cancel,closed_matrix_identity] at H
  change ClosedTransport.matId=ClosedTransport.matMul N M at H
  have E:=ClosedTransport.adjugate_right_inverse M (closed_matrix_det A)
  change N=_
  calc
    N = ClosedTransport.matMul N ClosedTransport.matId := (ClosedTransport.mat_id_right N).symm
    _ = ClosedTransport.matMul N (ClosedTransport.matMul M (ClosedTransport.adjugate M)) := by rw [E]
    _ = ClosedTransport.matMul (ClosedTransport.matMul N M) (ClosedTransport.adjugate M) :=
      (ClosedTransport.mat_mul_assoc ..).symm
    _ = _ := by rw [←H,ClosedTransport.mat_id_left]

def nodeTransportMatrix (x : XY) (i : InternalNode) : ClosedTransport.Mat ℂ :=
  closedMatrix (normalizedNodeDifference x i)

lemma node_transport_det (x : XY) (i : InternalNode) :
    ClosedTransport.det (nodeTransportMatrix x i)=1 := closed_matrix_det _

lemma node_transport_root (x : XY) :
    nodeTransportMatrix x rootNode=ClosedTransport.matId := by
  unfold nodeTransportMatrix
  rw [normalized_node_root,closed_matrix_identity]

lemma actual_edge_matrix (x : XY) (e : Internal) :
    closedMatrix (relativeFaceHolonomy x e)=
      ClosedTransport.matMul (ClosedTransport.adjugate (nodeTransportMatrix x (lastNode e)))
        (nodeTransportMatrix x (firstNode e)) := by
  rw [relative_edge_from_nodes,closed_matrix_product_reverse,closed_matrix_inverse]
  rfl

lemma actual_edge_trace (x : XY) (e : Internal) :
    ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x e)) =
      ClosedTransport.tr (ClosedTransport.matMul (nodeTransportMatrix x (firstNode e))
        (ClosedTransport.adjugate (nodeTransportMatrix x (lastNode e)))) := by
  rw [actual_edge_matrix,ClosedTransport.trace_product_swap]

lemma positive_trace_relative_from_edges (x : XY)
    (h : ∀e:Internal,ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x e))=2) :
    ∀i j:InternalNode,
      ClosedTransport.tr (ClosedTransport.matMul (nodeTransportMatrix x i)
        (ClosedTransport.adjugate (nodeTransportMatrix x j)))=2 := by
  intro i j
  by_cases L:i.1<j.1
  · let e:Internal:=⟨⟨(i.1,j.1),L⟩,j.2⟩
    simpa only [actual_edge_trace,firstNode,lastNode] using h e
  · by_cases E:i=j
    · subst j
      rw [ClosedTransport.adjugate_right_inverse _ (node_transport_det ..)]
      rfl
    · have J:j.1<i.1 := by
        have N:i.1≠j.1 := fun H=>E (Subtype.ext H)
        exact lt_of_le_of_ne (le_of_not_gt L) (Ne.symm N)
      let e:Internal:=⟨⟨(j.1,i.1),J⟩,i.2⟩
      have H:ClosedTransport.tr (ClosedTransport.matMul (nodeTransportMatrix x j)
          (ClosedTransport.adjugate (nodeTransportMatrix x i)))=2 := by
        simpa only [actual_edge_trace,firstNode,lastNode] using h e
      unfold ClosedTransport.tr ClosedTransport.matMul ClosedTransport.adjugate at H ⊢
      linear_combination H

lemma positive_trace_nodes_from_edges (x : XY)
    (h : ∀e:Internal,ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x e))=2) :
    ∀i:InternalNode,ClosedTransport.tr (nodeTransportMatrix x i)=2 := by
  intro i
  have H:=positive_trace_relative_from_edges x h i rootNode
  rw [node_transport_root] at H
  have E : ClosedTransport.adjugate (ClosedTransport.matId:ClosedTransport.Mat ℂ)=ClosedTransport.matId := by
    apply ClosedTransport.mat_ext <;>
      simp [ClosedTransport.adjugate,ClosedTransport.matId,ClosedTransport.scalarMat]
  rw [E,ClosedTransport.mat_id_right] at H
  exact H

/-- In the physical positive-trace simultaneous exceptional locus,
all six closed relative transports act as one unipotent family on
the same spinor basis. Their eigenline parameter is one common ray
and their Jordan coefficients are node differences. -/
theorem physical_positive_trace_joint_stratum (x : XY)
    (h : ∀e:Internal,ClosedTransport.tr (closedMatrix (relativeFaceHolonomy x e))=2)
    (i0 : InternalNode) (hn : nodeTransportMatrix x i0≠ClosedTransport.matId) :
    ∃z w:Spinor,∃t:InternalNode→ℂ,areaDet z w≠0 ∧
      (∀e:Internal,transport (relativeFaceHolonomy x e) z=z ∧
       transport (relativeFaceHolonomy x e) w=spinAdd w (scale (t (firstNode e)-t (lastNode e)) z)) := by
  obtain ⟨z,w,t,hzw,Z,W,P⟩:=ClosedTransport.joint_relative_parameter_difference
    (nodeTransportMatrix x) (positive_trace_nodes_from_edges x h) (node_transport_det x)
    (positive_trace_relative_from_edges x h) i0 hn
  refine ⟨z,w,t,hzw,?_⟩
  intro e
  have I:=ClosedTransport.inverse_unipotent_coordinates (nodeTransportMatrix x (lastNode e))
    z w (t (lastNode e)) (node_transport_det ..) (Z _) (W _)
  change ClosedTransport.applyMat (closedMatrix (relativeFaceHolonomy x e)) z=z ∧
    ClosedTransport.applyMat (closedMatrix (relativeFaceHolonomy x e)) w=
      ClosedTransport.vadd w (ClosedTransport.smul (t (firstNode e)-t (lastNode e)) z)
  rw [actual_edge_matrix,ClosedTransport.matrix_prod_action,ClosedTransport.matrix_prod_action,
    Z,W,I.1,ClosedTransport.transport_add,ClosedTransport.transport_linear_scale,I.1,I.2]
  constructor
  · rfl
  · apply Prod.ext <;> simp [ClosedTransport.vadd,ClosedTransport.smul] <;> ring

#print axioms relative_edge_from_nodes
#print axioms actual_triangle_holonomy
#print axioms physical_positive_trace_joint_stratum
end
end LQG.SpinFoam.Melon
