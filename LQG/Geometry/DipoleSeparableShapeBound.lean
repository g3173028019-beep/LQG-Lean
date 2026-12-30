import LQG.Geometry.TetraDipoleJointReadout
/-! A geometry-only bipartite entanglement witness. All single-node
constraints are the exact magnetic shape region, previously proved
sufficient over the real scalar field. A separable preparation is an
arbitrary finite convex mixture of independent local quantum states. -/
namespace LQG.Geometry.DipoleSeparableShapeBound
open Lean.Grind Std
open LQG.Geometry.TetraShapePolarization LQG.Geometry.TetraShapeTomography
open LQG.Geometry.TetraShapeRealization LQG.Geometry.TetraDipoleJointReadout
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast
abbrev Shape (R:Type) := Setting→R
def legal (x:Shape R) := x .e01+x .e12+x .e02=0 ∧
  2*((x .e01)^2+(x .e12)^2+(x .e02)^2)+(x .orientation)^2≤3
def prepared (x:Shape R) := ∃s:List (State R),s.length≤2 ∧ H s=1 ∧
  B1 s=x .e01+1 ∧ B2 s=x .e12+1 ∧ B3 s=x .e02+1 ∧ Q4 s=x .orientation

theorem shape_iff (roots:HasRoots R) (x:Shape R) : prepared x ↔ legal x := by
  unfold prepared;rw [measured_iff roots];unfold legal;constructor <;> intro h <;> grind

structure Term (R:Type) where
  w:R
  l:Shape R
  r:Shape R
def weight (L:List (Term R)) := sumF L Term.w
def marginal (L:List (Term R)) (get:Term R→Shape R) (s:Setting) := sumF L (fun t=>t.w*get t s)
def correlation (L:List (Term R)) (s t:Setting) := sumF L (fun u=>u.w*u.l s*u.r t)
def allowed (L:List (Term R)) := ∀x,x∈L→0≤x.w ∧ legal x.l ∧ legal x.r
def model (C:Setting→Setting→R) (L:List (Term R)) := allowed L ∧ weight L=1 ∧
  (∀s,marginal L Term.l s=0 ∧ marginal L Term.r s=0) ∧ ∀s t,correlation L s t=C s t

def W (x y:Shape R) := 2*(x .e01*y .e01+x .e12*y .e12+x .e02*y .e02)-x .orientation*y .orientation
theorem product_bound (x y:Shape R) (hx:legal x) (hy:legal y) : W x y≤3 := by
  have h1:=sq_nonneg (x .e01-y .e01);have h2:=sq_nonneg (x .e12-y .e12)
  have h3:=sq_nonneg (x .e02-y .e02);have h4:=sq_nonneg (x .orientation+y .orientation)
  unfold legal at hx hy;unfold W;grind

theorem witness (L:List (Term R)) (h:allowed L) :
    2*(correlation L .e01 .e01+correlation L .e12 .e12+correlation L .e02 .e02)-
    correlation L .orientation .orientation≤3*weight L := by
  induction L with
  | nil=>simp [correlation,weight,sumF];grind
  | cons p L ih=>
    have hh:=h p (.head _);have ht:=ih (fun x hx=>h x (.tail _ hx))
    have b:=OrderedRing.mul_le_mul_of_nonneg_left (product_bound _ _ hh.2.1 hh.2.2) hh.1
    simp only [correlation,weight,sumF,List.map_cons,List.sum_cons] at ht ⊢;unfold W at b;grind

def noisy (v:R) (s t:Setting) : R := v*(correlation2 s t:R)/2

theorem invTwo : (2:R)*(2:R)⁻¹=1 :=
  Field.mul_inv_cancel (by have h:=OrderedRing.zero_lt_one (R:=R);grind)

theorem visibility_necessary (v:R) (L:List (Term R)) (hl:model (noisy v) L) : 3*v≤1 := by
  have h:=witness L hl.1;rw [hl.2.1] at h
  simp only [hl.2.2.2,noisy,correlation2,Field.div_eq_mul_inv] at h
  have h2:=invTwo (R:=R);grind

#print axioms shape_iff
#print axioms visibility_necessary
end LQG.Geometry.DipoleSeparableShapeBound
