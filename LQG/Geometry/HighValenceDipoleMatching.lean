import LQG.Geometry.HighValenceDipoleState
import LQG.Geometry.GraphGeometry

namespace LQG.Geometry.HighValenceDipoleMatching
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.HighValenceDipoleState
open LQG.Geometry.HighValenceHaarRank (allProjector)
open LQG.Geometry.HighValenceRealHaar (P_commutes)
open LQG.Geometry.VertexJointGaussRank (P_range)
open LQG.Geometry.VertexGaugeFlow (net group_gauss_iff)
open LQG.Geometry.GraphVertexFlags
open LQG.Geometry.GraphGeometry
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def eL (ι:Type) : ι≃Flag (Γ ι) false where
  toFun i:=⟨Sum.inl i,rfl⟩
  invFun f:=Sum.elim id id f.val
  left_inv i:=rfl
  right_inv f:=by rcases f with ⟨f,h⟩;cases f with | inl i=>rfl | inr i=>cases (show true=false from h)

def eR (ι:Type) : ι≃Flag (Γ ι) true where
  toFun i:=⟨Sum.inr i,rfl⟩
  invFun f:=Sum.elim id id f.val
  left_inv i:=rfl
  right_inv f:=by rcases f with ⟨f,h⟩;cases f with | inl i=>cases (show false=true from h) | inr i=>rfl

def basisL (n:ι→ℕ) : LocalBasis (Γ ι) n false≃B n := Equiv.piCongrLeft' (fun f=>Fin (labels (Γ ι) n false f+1)) (eL ι).symm

def basisR (n:ι→ℕ) : LocalBasis (Γ ι) n true≃B n := Equiv.piCongrLeft' (fun f=>Fin (labels (Γ ι) n true f+1)) (eR ι).symm

def toLeft (n:ι→ℕ) (A:Mat (B n)) : LocalMat (Γ ι) n false := A.submatrix (basisL n) (basisL n)
def toRight (n:ι→ℕ) (A:Mat (B n)) : LocalMat (Γ ι) n true := A.submatrix (basisR n) (basisR n)
def leftInsert (n:ι→ℕ) (A:Mat (B n)) := graphInsert (Γ ι) n false (toLeft n A)
def rightInsert (n:ι→ℕ) (A:Mat (B n)) := graphInsert (Γ ι) n true (toRight n A)

theorem insertL (n:ι→ℕ) (A:Mat (B n)) : leftInsert n A=pairTensor n A 1 := by
  ext p q
  unfold leftInsert graphInsert graphTensor
  rw [Fintype.prod_bool]
  simp only [slot,(show true≠false from by decide),dif_neg,dif_pos]
  have h:toRight n (1:Mat (B n))=1 := submatrix_one_equiv _
  rw [←h]
  change (1:Mat (B n)) (right n p) (right n q)*A (left n p) (left n q)=pairTensor n A 1 p q
  exact mul_comm _ _

theorem insertR (n:ι→ℕ) (A:Mat (B n)) : rightInsert n A=pairTensor n 1 A := by
  ext p q
  unfold rightInsert graphInsert graphTensor
  rw [Fintype.prod_bool]
  simp only [slot,Bool.false_ne_true,dif_neg,dif_pos]
  have h:toLeft n (1:Mat (B n))=1 := submatrix_one_equiv _
  rw [←h]
  change A (right n p) (right n q)*(1:Mat (B n)) (left n p) (left n q)=pairTensor n 1 A p q
  exact mul_comm _ _

theorem left_action (n:ι→ℕ) (f:Fintype (I n)) (A W:Mat (B n)) : @Matrix.mulVec (I n) (I n) ℂ _ f (leftInsert n A) (graphVec n W)=graphVec n (A*W) := by
  rw [insertL,tensor_action_any n f A 1 W,transpose_one,mul_one]

theorem right_action (n:ι→ℕ) (f:Fintype (I n)) (A W:Mat (B n)) : @Matrix.mulVec (I n) (I n) ℂ _ f (rightInsert n A) (graphVec n W)=graphVec n (W*Aᵀ) := by
  rw [insertR,tensor_action_any n f 1 A W,one_mul]

theorem matched (n:ι→ℕ) (f g:Fintype (I n)) (A:Mat (B n)) (hA:Aᴴ=A) (hclose:∀v,gauss (geomLegs n) v → gauss (geomLegs n) (A*ᵥv)) :
    @Matrix.mulVec (I n) (I n) ℂ _ f (leftInsert n A) (state n)=@Matrix.mulVec (I n) (I n) ℂ _ g (rightInsert n Aᵀ) (state n) := by
  unfold state
  rw [left_action,right_action,transpose_transpose,P_commutes n A hA hclose]

theorem applied_fixed (n:ι→ℕ) (A:Mat (B n)) (hclose:∀v,gauss (geomLegs n) v → gauss (geomLegs n) (A*ᵥv)) : graphVec n (A*allProjector n)∈magneticFixed (Γ ι) n := by
  intro g
  rw [actual_action n g]
  have hl:net n (g false)*(A*allProjector n)=A*allProjector n := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [←mulVec_mulVec]
    have hg:gauss (geomLegs n) ((A*allProjector n)*ᵥv) := by rw [←mulVec_mulVec];exact hclose _ (P_range n v)
    exact (group_gauss_iff n _).mpr hg (g false)
  rw [tensor_action_any n _ (net n (g false)) (cjM (net n (g true))) (A*allProjector n),hl]
  change graphVec n ((A*allProjector n)*(net n (g true))ᴴ)=graphVec n (A*allProjector n)
  rw [mul_assoc,right_net n (g true)]

#print axioms matched
#print axioms applied_fixed
end
end LQG.Geometry.HighValenceDipoleMatching
