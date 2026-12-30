import LQG.Geometry.ActualVolume
import LQG.Canonical.CubicDustQuantumGeometryScale
import Mathlib.Tactic.NoncommRing

/-! Arbitrary-spin cubical six-arm physical signed volume (HLL Eq.36).
Translate the eight noncoplanar terms into the exact three centered
angular differences in the source, without a spin-1/2 specialization,
projection to an intertwiner basis, or assuming any matrix elements. -/
namespace LQG.Canonical.HLLActualCenteredVolume
open Matrix Finset
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.PauliGrasp
open LQG.Geometry.FluxTetrahedron
open LQG.Canonical.CubicDustQuantumGeometryScale
noncomputable section
set_option maxRecDepth 8192
attribute [local instance] Classical.decEq

def axis (i : Fin 6) : Fin 3 := ⟨i.val/2,by have := i.isLt; omega⟩
def sg (i : Fin 6) : Int := if i.val%2=0 then 1 else -1
def basisVec (i : Fin 3) : V := fun j => if j=i then 1 else 0
def tangents (i : Fin 6) : V := (sg i : ℝ) • basisVec (axis i)

theorem jac_basis (i j k : Fin 3) :
    jac (basisVec i) (basisVec j) (basisVec k) = (eps i j k : ℝ) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [jac,basisVec,eps,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]

theorem jac_scale (a b c : ℝ) (u v w : V) :
    jac (a • u) (b • v) (c • w) = a*b*c*jac u v w := by
  simp [jac, cross_apply, vec3_dotProduct, Pi.smul_apply, Matrix.vecHead, Matrix.vecTail]
  ring

def weight (t : Triple (Fin 6)) : Int :=
  sg t.1 * sg t.2.1 * sg t.2.2 * eps (axis t.1) (axis t.2.1) (axis t.2.2)

theorem weight_range (t : Triple (Fin 6)) : weight t = -1 ∨ weight t=0 ∨ weight t=1 := by
  rcases t with ⟨i,j,k⟩
  have a (i : Fin 6) : sg i = 1 ∨ sg i = -1 := by unfold sg; split_ifs <;> simp
  have b (i j k : Fin 3) : eps i j k = -1 ∨ eps i j k=0 ∨ eps i j k=1 := by
    unfold eps
    split_ifs <;> simp
  rcases a i with h₁|h₁ <;> rcases a j with h₂|h₂ <;> rcases a k with h₃|h₃ <;>
    rcases b (axis i) (axis j) (axis k) with h₄|h₄|h₄ <;>
    simp [weight,h₁,h₂,h₃,h₄]

theorem orientation_weight (t : Triple (Fin 6)) :
    orientation tangents t = (weight t : ℝ) := by
  have hj : jac (tangents t.1) (tangents t.2.1) (tangents t.2.2) = (weight t : ℝ) := by
    rw [tangents,tangents,tangents,jac_scale,jac_basis,weight]
    push_cast
    ring
  unfold orientation
  rw [hj]
  rcases weight_range t with h|h|h <;> rw [h] <;> norm_num

def active : Finset (Triple (Fin 6)) := {(0,2,4),(0,2,5),(0,3,4),(0,3,5),
  (1,2,4),(1,2,5),(1,3,4),(1,3,5)}

theorem active_subset : active ⊆ triples (ι:=Fin 6) := by decide

theorem inactive_zero (t : Triple (Fin 6)) (ht : t ∈ triples (ι:=Fin 6))
    (ha : t ∉ active) : weight t = 0 := by
  have h : ∀ t : Triple (Fin 6), t ∈ triples (ι:=Fin 6) → t ∉ active → weight t=0 := by decide
  exact h t ht ha

theorem active_expansion (n : Fin 6 → ℕ) :
    actualQ n tangents =
      grasp (geomLegs n) (0,2,4) - grasp (geomLegs n) (0,2,5)
      - grasp (geomLegs n) (0,3,4) + grasp (geomLegs n) (0,3,5)
      - grasp (geomLegs n) (1,2,4) + grasp (geomLegs n) (1,2,5)
      + grasp (geomLegs n) (1,3,4) - grasp (geomLegs n) (1,3,5) := by
  unfold actualQ raw
  simp_rw [orientation_weight]
  have hs : (∑ t ∈ triples (ι:=Fin 6), (((weight t : ℝ) : ℂ) • grasp (geomLegs n) t)) =
      ∑ t ∈ active, (((weight t : ℝ) : ℂ) • grasp (geomLegs n) t) := by
    symm
    apply Finset.sum_subset active_subset
    intro t ht ha
    rw [inactive_zero t ht ha]
    simp
  rw [hs]
  have hset : ∑ t ∈ active, (((weight t : ℝ) : ℂ) • grasp (geomLegs n) t) =
    (((weight (0,2,4) : ℝ) : ℂ) • grasp (geomLegs n) (0,2,4)) +
    (((weight (0,2,5) : ℝ) : ℂ) • grasp (geomLegs n) (0,2,5)) +
    (((weight (0,3,4) : ℝ) : ℂ) • grasp (geomLegs n) (0,3,4)) +
    (((weight (0,3,5) : ℝ) : ℂ) • grasp (geomLegs n) (0,3,5)) +
    (((weight (1,2,4) : ℝ) : ℂ) • grasp (geomLegs n) (1,2,4)) +
    (((weight (1,2,5) : ℝ) : ℂ) • grasp (geomLegs n) (1,2,5)) +
    (((weight (1,3,4) : ℝ) : ℂ) • grasp (geomLegs n) (1,3,4)) +
    (((weight (1,3,5) : ℝ) : ℂ) • grasp (geomLegs n) (1,3,5)) := by
    simp [active,Finset.sum_insert,add_assoc]
  rw [hset]
  have w₀ : weight (0,2,4)=1 := by decide
  have w₁ : weight (0,2,5)= -1 := by decide
  have w₂ : weight (0,3,4)= -1 := by decide
  have w₃ : weight (0,3,5)=1 := by decide
  have w₄ : weight (1,2,4)= -1 := by decide
  have w₅ : weight (1,2,5)=1 := by decide
  have w₆ : weight (1,3,4)=1 := by decide
  have w₇ : weight (1,3,5)= -1 := by decide
  simp only [w₀,w₁,w₂,w₃,w₄,w₅,w₆,w₇,Int.cast_one,Int.cast_neg,Complex.ofReal_one,
    Complex.ofReal_neg,one_smul,neg_smul,sub_eq_add_neg]

def centeredGeneric {m : Type} [Fintype m] [DecidableEq m]
    (J : Legs (Fin 6) m) (i : Fin 3) (a : Axis) : Mat m :=
  J ⟨2*i.val,by have := i.isLt; omega⟩ a -
  J ⟨2*i.val+1,by have := i.isLt; omega⟩ a

def determinant3 {m : Type} [Fintype m] [DecidableEq m] (A B C : Axis → Mat m) : Mat m :=
  A .x * B .y * C .z + A .y * B .z * C .x + A .z * B .x * C .y -
  A .x * B .z * C .y - A .z * B .y * C .x - A .y * B .x * C .z

theorem det_sub_left {m : Type} [Fintype m] [DecidableEq m] (A A' B C : Axis → Mat m) :
    determinant3 (A-A') B C = determinant3 A B C - determinant3 A' B C := by
  simp only [determinant3,Pi.sub_apply,sub_mul]
  abel
theorem det_sub_middle {m : Type} [Fintype m] [DecidableEq m] (A B B' C : Axis → Mat m) :
    determinant3 A (B-B') C = determinant3 A B C - determinant3 A B' C := by
  simp only [determinant3,Pi.sub_apply,mul_sub,sub_mul]
  abel
theorem det_sub_right {m : Type} [Fintype m] [DecidableEq m] (A B C C' : Axis → Mat m) :
    determinant3 A B (C-C') = determinant3 A B C - determinant3 A B C' := by
  simp only [determinant3,Pi.sub_apply,mul_sub]
  abel

theorem centered_expand {m : Type} [Fintype m] [DecidableEq m] (J : Legs (Fin 6) m) :
    grasp J (0,2,4) - grasp J (0,2,5) - grasp J (0,3,4) + grasp J (0,3,5) -
      grasp J (1,2,4) + grasp J (1,2,5) + grasp J (1,3,4) - grasp J (1,3,5) =
      grasp (centeredGeneric J) (0,1,2) := by
  change determinant3 (J 0) (J 2) (J 4) - determinant3 (J 0) (J 2) (J 5) -
    determinant3 (J 0) (J 3) (J 4) + determinant3 (J 0) (J 3) (J 5) -
    determinant3 (J 1) (J 2) (J 4) + determinant3 (J 1) (J 2) (J 5) +
    determinant3 (J 1) (J 3) (J 4) - determinant3 (J 1) (J 3) (J 5) =
      determinant3 (J 0-J 1) (J 2-J 3) (J 4-J 5)
  simp only [det_sub_left,det_sub_middle,det_sub_right]
  abel

def centered (n : Fin 6 → ℕ) := centeredGeneric (geomLegs n)

/-- Actual original signed volume, any six spins, in exactly the
source's ordered eps contraction of centered flux vectors. -/
theorem centered_eq (n : Fin 6 → ℕ) :
    actualQ n tangents = grasp (centered n) (0,1,2) := by
  rw [active_expansion]
  exact centered_expand (geomLegs n)

#print axioms orientation_weight
#print axioms active_expansion
#print axioms centered_eq
end
end LQG.Canonical.HLLActualCenteredVolume
