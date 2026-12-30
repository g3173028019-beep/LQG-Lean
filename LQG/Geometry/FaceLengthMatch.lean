import LQG.Geometry.GraphLength

namespace LQG.Geometry.FaceLengthMatch
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Kinematics LQG.Kinematics.Graph.Spin
open LQG.Geometry.GraphVertexFlags LQG.Geometry.GraphGeometry LQG.Geometry.GraphLength
variable {V E:Type} [Fintype V] [Fintype E] [DecidableEq V]
local instance : DecidableEq E := Classical.decEq E
variable (Γ:LQG.Kinematics.Graph V E) (n:E→ℕ)

/-- A graph edge represents a shared face; its other incident flags pair
 the three boundary edges of that face. Ordering is explicit and local. -/
structure FacePairing (link:E) where
  different : Γ.source link≠Γ.target link
  leftOrder : Fin 4 ≃ Flag Γ (Γ.source link)
  rightOrder : Fin 4 ≃ Flag Γ (Γ.target link)
  leftFace : Fin 4
  rightFace : Fin 4
  leftIncident : leftOrder leftFace=⟨Sum.inl link,rfl⟩
  rightIncident : rightOrder rightFace=⟨Sum.inr link,rfl⟩
  pairing : {k:Fin 4 // k≠leftFace} ≃ {k:Fin 4 // k≠rightFace}

def mismatch (κ:ℝ) {link:E} (I:FacePairing Γ link) (k:{i:Fin 4 // i≠I.leftFace}) :
    Matrix (Indices n) (Indices n) ℂ :=
  vertexLength Γ n I.leftOrder κ I.leftFace k.val -
  vertexLength Γ n I.rightOrder κ I.rightFace (I.pairing k).val

theorem mismatch_preserves (κ:ℝ) {link:E} (I:FacePairing Γ link) (k:{i:Fin 4 // i≠I.leftFace})
    (x:Indices n→ℂ) (hx:x∈magneticFixed Γ n) : mismatch Γ n κ I k*ᵥx∈magneticFixed Γ n := by
  unfold mismatch
  rw [sub_mulVec]
  exact (magneticFixed Γ n).sub_mem
    (vertex_length_preserves Γ n I.leftOrder κ I.leftFace k.val k.property.symm x hx)
    (vertex_length_preserves Γ n I.rightOrder κ I.rightFace (I.pairing k).val (I.pairing k).property.symm x hx)

theorem mismatch_herm (κ:ℝ) {link:E} (I:FacePairing Γ link) (k:{i:Fin 4 // i≠I.leftFace}) :
    (mismatch Γ n κ I k)ᴴ=mismatch Γ n κ I k := by
  simp [mismatch,conjTranspose_sub,vertex_length_herm]

def shapeMaster (κ:ℝ) {link:E} (I:FacePairing Γ link) : Matrix (Indices n) (Indices n) ℂ :=
  ∑ k : {i:Fin 4 // i≠I.leftFace}, (mismatch Γ n κ I k)ᴴ*mismatch Γ n κ I k

theorem master_positive (κ:ℝ) {link:E} (I:FacePairing Γ link) : 0 ≤ shapeMaster Γ n κ I := by
  unfold shapeMaster
  apply Finset.sum_nonneg
  intro k _
  exact star_mul_self_nonneg _

theorem master_preserves (κ:ℝ) {link:E} (I:FacePairing Γ link)
    (x:Indices n→ℂ) (hx:x∈magneticFixed Γ n) : shapeMaster Γ n κ I*ᵥx∈magneticFixed Γ n := by
  unfold shapeMaster
  rw [sum_mulVec]
  apply (magneticFixed Γ n).sum_mem
  intro k _
  rw [mismatch_herm,←mulVec_mulVec]
  exact mismatch_preserves Γ n κ I k _ (mismatch_preserves Γ n κ I k x hx)

/-- Exact finite joint-kernel theorem, without imposing commutativity of
 the individual measured edge lengths. -/
theorem gram_sum_kernel {J m:Type} [Fintype J] [Fintype m] (A:J→Matrix m m ℂ) (w:m→ℂ) :
    (∑ j,(A j)ᴴ*A j)*ᵥw=0 ↔ ∀ j,A j*ᵥw=0 := by
  constructor
  · intro h
    have scalar (j:J) : star w ⬝ᵥ (((A j)ᴴ*A j)*ᵥw) = star (A j*ᵥw) ⬝ᵥ (A j*ᵥw) := by
      rw [←mulVec_mulVec,dotProduct_mulVec,←star_mulVec]
    have hz : (∑ j,star (A j*ᵥw) ⬝ᵥ(A j*ᵥw))=0 := by
      calc
        _ = ∑ j,star w ⬝ᵥ (((A j)ᴴ*A j)*ᵥw) := by simp_rw [scalar]
        _ = star w ⬝ᵥ ((∑ j,(A j)ᴴ*A j)*ᵥw) := by rw [sum_mulVec,dotProduct_sum]
        _ = 0 := by rw [h,dotProduct_zero]
    have hn (j:J):0 ≤ star (A j*ᵥw) ⬝ᵥ(A j*ᵥw):=dotProduct_star_self_nonneg _
    have hEach := (Fintype.sum_eq_zero_iff_of_nonneg hn).mp hz
    intro j
    exact dotProduct_star_self_eq_zero.mp (congrFun hEach j)
  · intro h
    rw [sum_mulVec]
    simp [←mulVec_mulVec,h]

def shapeMatching (κ:ℝ) {link:E} (I:FacePairing Γ link) (x:Indices n→ℂ) : Prop :=
  ∀ k:{i:Fin 4 // i≠I.leftFace},
    vertexLength Γ n I.leftOrder κ I.leftFace k.val*ᵥx =
    vertexLength Γ n I.rightOrder κ I.rightFace (I.pairing k).val*ᵥx

theorem master_zero_iff (κ:ℝ) {link:E} (I:FacePairing Γ link) (x:Indices n→ℂ) :
    shapeMaster Γ n κ I*ᵥx=0 ↔ shapeMatching Γ n κ I x := by
  unfold shapeMaster shapeMatching
  rw [gram_sum_kernel]
  simp only [mismatch,sub_mulVec,sub_eq_zero]

#print axioms mismatch_preserves
#print axioms master_positive
#print axioms master_preserves
#print axioms master_zero_iff
end
end LQG.Geometry.FaceLengthMatch
