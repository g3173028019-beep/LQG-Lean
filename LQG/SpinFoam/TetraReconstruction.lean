import LQG.SpinFoam.NodeClosure
import LQG.Geometry.FluxTetrahedron

/-! A compact stationary node with a nondegenerate oriented triple of
area vectors is realized by an actual tetrahedron, including its fourth
face and its volume. Reconstructs *one* spacelike tetrahedron; matching
area and normal across distinct tetrahedra does not enforce shape matching.
Native spin-foam data are used, not preset edge vectors. -/
namespace LQG.SpinFoam.Reconstruction
open Matrix Finset
open LQG.Geometry.FluxTetrahedron
open scoped BigOperators
noncomputable section

def Incident (a : Tet) := {f : Face // f.val.1=a ∨ f.val.2=a}
instance (a : Tet) : Fintype (Incident a) :=
  inferInstanceAs (Fintype {f : Face // f.val.1=a ∨ f.val.2=a})
theorem four_incident (a : Tet) : Fintype.card (Incident a)=4 := by fin_cases a <;> decide
def faceOrder (a : Tet) : Fin 4 ≃ Incident a := (Fintype.equivFinOfCardEq (four_incident a)).symm

def flux (D : VertexDatum) (a : Tet) (e : Face) : V :=
  fun k => ((D.twoSpin e:ℝ)/2) * nodeComponent D a k e
def orderedFlux (D : VertexDatum) (a : Tet) (o : Fin 4 ≃ Incident a) (i : Fin 4) : V :=
  flux D a (o i).val

theorem four_vector_sum (D : VertexDatum) (a : Tet) (o : Fin 4 ≃ Incident a) :
    ∑ i, orderedFlux D a o i=nodeClosure D a := by
  let inc (f : Face) : Prop := f.val.1=a ∨ f.val.2=a
  classical
  have absent (f : Face) (h : ¬inc f) : flux D a f=0 := by
    obtain ⟨hs,ht⟩ := not_or.mp h
    funext k
    simp [flux,nodeComponent,hs,ht]
  calc
    _ = ∑ i : Incident a, flux D a i.val :=
      Fintype.sum_equiv o _ _ (fun _ => rfl)
    _ = ∑ f ∈ univ.filter inc, flux D a f := by
      exact (Finset.sum_subtype (univ.filter inc) (by simp [inc]) (flux D a)).symm
    _ = ∑ f : Face, flux D a f := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f hf hn
      exact absent f (by simpa using hn)
    _ = nodeClosure D a := by funext k; simp [flux,nodeClosure,Finset.sum_apply]

theorem ordered_close (γ : ℝ) (D : VertexDatum) (a : Tet) (o : Fin 4 ≃ Incident a)
    (hmax : rate D=1)
    (hc : ∀ k,deriv (fun t => vertexKernel γ (rotateFrameAt D a k t) 1) 0=0) :
    orderedFlux D a o 3= -(orderedFlux D a o 0+orderedFlux D a o 1+orderedFlux D a o 2) := by
  have h := (stationary_rotations_iff_closure γ D a hmax).mp hc
  have hh : ∑ i, orderedFlux D a o i=0 := (four_vector_sum D a o).trans (funext h)
  simp only [Fin.sum_univ_four] at hh
  exact eq_neg_of_add_eq_zero_left (by linear_combination hh)

def reconstructedEdge (s : ℝ) (B C : V) : V := (-s) • (B ⨯₃ C)

theorem reconstructed_face (s : ℝ) (A B C : V) :
    face (reconstructedEdge s C A) (reconstructedEdge s A B)=((s^2/2)*jac A B C) • A := by
  funext i
  fin_cases i <;> simp [face,reconstructedEdge,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply] <;> ring

theorem jac_cycle (A B C : V) : jac B C A=jac A B C := by
  simp [jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  ring

theorem points_inward (A B C : V) (h : 0<jac A B C) :
   A ⬝ᵥ reconstructedEdge (Real.sqrt (2/jac A B C)) B C < 0 := by
  rw [reconstructedEdge,dotProduct_smul,smul_eq_mul]
  change -(Real.sqrt (2/jac A B C))*jac A B C<0
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr (by positivity))) h

/-- Order A,B,C so τ=A·(B×C)>0 (one orientation; interchange two incident
faces if needed). The negative root puts the opposite vertex behind the
outward face plane. Edges from the same origin are u,v,w. -/
theorem reconstruct_four (A B C D : V) (ht : 0<jac A B C) (hD : D= -(A+B+C)) :
    let s := Real.sqrt (2/jac A B C)
    let u := reconstructedEdge s B C
    let v := reconstructedEdge s C A
    let w := reconstructedEdge s A B
    face v w=A ∧ face w u=B ∧ face u v=C ∧ -face (v-u) (w-u)=D ∧
      (|jac u v w|/6)^2=(2/9)*jac A B C ∧ A ⬝ᵥ u<0 := by
  dsimp only
  let s := Real.sqrt (2/jac A B C)
  have coeff : (s^2/2)*jac A B C=1 := by
    rw [Real.sq_sqrt (show 0≤2/jac A B C by positivity)]
    field_simp [ht.ne']
  have hA := reconstructed_face s A B C
  have hB := reconstructed_face s B C A
  have hC := reconstructed_face s C A B
  rw [coeff,one_smul] at hA
  rw [jac_cycle,coeff,one_smul] at hB
  rw [jac_cycle B C A,jac_cycle A B C,coeff,one_smul] at hC
  refine ⟨hA,hB,hC,?_,?_,points_inward A B C ht⟩
  · rw [oriented_boundary,hA,hB,hC,hD]
  · rw [volume_from_faces,hA,hB,hC,←jac,abs_of_pos ht]

theorem stationary_tetrahedron (γ : ℝ) (D : VertexDatum) (a : Tet) (o : Fin 4 ≃ Incident a)
    (hmax : rate D=1) (hc : ∀ k,deriv (fun t => vertexKernel γ (rotateFrameAt D a k t) 1) 0=0)
    (ht : 0<jac (orderedFlux D a o 0) (orderedFlux D a o 1) (orderedFlux D a o 2)) :
    ∃ u v w : V, face v w=orderedFlux D a o 0 ∧ face w u=orderedFlux D a o 1 ∧
      face u v=orderedFlux D a o 2 ∧ -face (v-u) (w-u)=orderedFlux D a o 3 ∧
      (|jac u v w|/6)^2=(2/9)*jac (orderedFlux D a o 0) (orderedFlux D a o 1) (orderedFlux D a o 2) ∧
      orderedFlux D a o 0 ⬝ᵥ u<0 := by
  let E := orderedFlux D a o
  let s := Real.sqrt (2/jac (E 0) (E 1) (E 2))
  exact ⟨reconstructedEdge s (E 1) (E 2),reconstructedEdge s (E 2) (E 0),reconstructedEdge s (E 0) (E 1),
    reconstruct_four _ _ _ _ ht (ordered_close γ D a o hmax hc)⟩

#print axioms four_vector_sum
#print axioms stationary_tetrahedron
end
end LQG.SpinFoam.Reconstruction
