import LQG.Canonical.SpinCrossSquare
import LQG.Canonical.TransverseGrasp
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Adapted insertion along the third edge of a trivalent frame.
The extra spin-½ index may be left as a product representation: the two
parallel copies have only their *total* generator in the oriented volume.
The two oppositely ordered zero-orientation faces are explicitly omitted
by the actual tangent signs, not by a postulated effective coupling. -/
namespace LQG.Canonical.Attached
noncomputable section
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FluxTetrahedron LQG.Geometry.SpinParity
open LQG.Canonical.SpinCross LQG.Canonical.ThreeGauss LQG.Canonical.Transverse
open LQG.Kinematics.Graph.SpinDiff
set_option backward.isDefEq.respectTransparency false
variable {I:Type} [DecidableEq I] [Fintype I]
abbrev π2 (a:Axis):=half (index a)
abbrev B (n:Fin 3→ℕ):= SpinBasis n × Fin 2
def left (A:Mat I):Mat (I×Fin 2):= A⊗ₖ(1:Two)
def right (C:Two):Mat (I×Fin 2):= (1:Mat I)⊗ₖC

theorem tensor_sub (A B:Mat I) (C:Two): (A-B)⊗ₖC=A⊗ₖC-B⊗ₖC:=by
  ext ⟨i,j⟩ ⟨k,l⟩;simp [kronecker_apply,sub_mul]
theorem left_mul (A B:Mat I):left A*left B=left (A*B):=by simp [left,←mul_kronecker_mul]
theorem left_add (A B:Mat I):left (A+B)=left A+left B:=add_kronecker _ _ _
theorem left_sub (A B:Mat I):left (A-B)=left A-left B:=tensor_sub _ _ _
theorem left_right (A:Mat I) (C:Two):left A*right C=A⊗ₖ C:=by simp [left,right,←mul_kronecker_mul]

def jFour (n:Fin 3→ℕ):Legs (Fin 4) (B n):=
  ![fun a=>left (geomLegs n 0 a),fun a=>left (geomLegs n 1 a),fun a=>left (geomLegs n 2 a),fun a=>right (π2 a)]
def tanFour:Fin 4→V:= ![frame 0, frame 1, frame 2, frame 2]
def afterQ (n:Fin 3→ℕ):Mat (B n):=raw (jFour n) triples (orientation tanFour)
def afterV (κ:ℝ) (n:Fin 3→ℕ):Mat (B n):=cfc (shape κ) (afterQ n)

theorem split_four (n:Fin 3→ℕ): afterQ n=
    grasp (jFour n) (0,1,2)+grasp (jFour n) (0,1,3) :=by
  have ts:(triples (ι:=Fin 4))={(0,1,2),(0,1,3),(0,2,3),(1,2,3)}:=by decide
  have o012:orientation tanFour (0,1,2)=1:=by norm_num [orientation,tanFour,frame,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  have o013:orientation tanFour (0,1,3)=1:=by norm_num [orientation,tanFour,frame,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  have o023:orientation tanFour (0,2,3)=0:=by norm_num [orientation,tanFour,frame,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  have o123:orientation tanFour (1,2,3)=0:=by norm_num [orientation,tanFour,frame,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  simp [afterQ,raw,ts,o012,o013,o023,o123]

def X (n:Fin 3→ℕ):Axis→Mat (SpinBasis n):=crossOp (geomLegs n 0) (geomLegs n 1)
private theorem reorder {M:Type} [AddCommGroup M] (a b c d e f:M):
    a+b+c-d-e-f=(b-e)+(c-d)+(a-f) :=by abel

theorem split_operator (n:Fin 3→ℕ):afterQ n=left (actualQ n frame)+
    (X n .x⊗ₖπ2 .x+X n .y⊗ₖπ2 .y+X n .z⊗ₖπ2 .z) :=by
  have ht:(triples (ι:=Fin 3))={ia}:=by decide
  have ho:orientation frame ia=1:=by norm_num [orientation,ia,frame,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  have old:actualQ n frame=grasp (geomLegs n) ia:=by simp only [actualQ,raw,ht,Finset.sum_singleton,ho,Complex.ofReal_one,one_smul]
  have j0 a:jFour n 0 a=left (geomLegs n 0 a):=rfl
  have j1 a:jFour n 1 a=left (geomLegs n 1 a):=rfl
  have j2 a:jFour n 2 a=left (geomLegs n 2 a):=rfl
  have j3 a:jFour n 3 a=right (π2 a):=rfl
  rw [split_four,old]
  congr 1
  · simp only [grasp,ia,j0,j1,j2,left_mul,left_sub,left_add]
  · simp only [grasp,j0,j1,j3,left_mul,left_right,X,crossOp,tensor_sub]
    exact reorder _ _ _ _ _ _

theorem herm_after (n:Fin 3→ℕ): (afterQ n).IsHermitian :=by
  rw [split_operator]
  have leftH (A:Mat (SpinBasis n)) (h:A.IsHermitian) : (left A).IsHermitian:=by
    change (A⊗ₖ(1:Two))ᴴ=_
    rw [conjTranspose_kronecker,h.eq,conjTranspose_one];rfl
  have hCross (a b:Axis):
      (geomLegs n 0 a*geomLegs n 1 b).IsHermitian:=by
    change (geomLegs n 0 a*geomLegs n 1 b)ᴴ=_
    rw [conjTranspose_mul,legs_herm,legs_herm,legs_commute n 0 1 (by decide)]
  have hx (a:Axis):(X n a).IsHermitian:=by
    cases a <;> exact (hCross _ _).sub (hCross _ _)
  have halfH (a:Axis):(π2 a).IsHermitian:=by
    change (half (index a))ᴴ=half (index a)
    have h:=J_hermitian 1 (index a);simpa only [LQG.Kinematics.Graph.SpinDiff.J,LQG.Canonical.FundGrasp.fundamental_generator] using h
  have t (a:Axis):(X n a⊗ₖπ2 a).IsHermitian:=by
    change (X n a⊗ₖπ2 a)ᴴ=_;rw [conjTranspose_kronecker,(hx a).eq,(halfH a).eq]
  exact (leftH _ (actual_herm _ _)).add (((t .x).add (t .y)).add (t .z))

#print axioms split_operator
#print axioms herm_after
end
end LQG.Canonical.Attached
