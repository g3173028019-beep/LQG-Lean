import LQG.SpinFoam.FaceNormalPair
import LQG.SpinFoam.FutureFrames

/-! Pulling global timelike normals to a tetrahedron's rest frame removes
its timelike part. Therefore one barycentric identity in Hermitian matrices
controls all five local spatial closure equations. -/
namespace LQG.SpinFoam
open Complex Matrix Finset
open scoped ComplexConjugate BigOperators
noncomputable section

def restMap (X : Frame) : Mat2 →ₗ[ℝ] Mat2 where
  toFun H := (X⁻¹).val*H*(X⁻¹).valᴴ
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' r H := by rw [Matrix.mul_smul,smul_mul_assoc];rfl

def restAxis (X : Frame) (k : Fin 3) := (normalRead k).comp (restMap X)

theorem rest_relative (X Y : Frame) : restMap X (boostGram Y)=boostGram (X⁻¹*Y) :=
  (relative_gram _ _).symm

theorem read_identity (k : Fin 3) : normalRead k (1:Mat2)=0 := by
  change ((LightlikePort.pauli k*1).trace/2).re=0
  fin_cases k <;> simp [LightlikePort.pauli,trace_fin_two]

theorem rest_self (X : Frame) (k : Fin 3) : restAxis X k (boostGram X)=0 := by
  change normalRead k (restMap X (boostGram X))=_
  rw [rest_relative,inv_mul_cancel]
  simpa [boostGram] using read_identity k

theorem rest_face_components (X Y : Frame) {xi eta z : Spinor} (hz : z≠(0,0))
    (ux : sizeSq xi=1) (uy : sizeSq eta=1) (hm : lorentzRatio X Y z xi eta=1)
    (h : ∀ w,tangentGap X Y z w=0) (r : ℝ) (hr : sizeSq (transport Y z)/sizeSq (transport X z)=r)
    (c s : ℝ) (hc : boostC r=(c:ℂ)) (hs : boostS r=(s:ℂ)) (k : Fin 3) :
    restAxis X k (boostGram Y)=s*boundaryAxis k xi ∧ restAxis Y k (boostGram X)=s*boundaryAxis k eta := by
  have HH := matrix_pair_from_wedge X Y hz ux uy hm h
  dsimp only at HH
  rw [hr,hc,hs] at HH
  constructor
  · change normalRead k (restMap X (boostGram Y))=_
    rw [rest_relative,HH.1]
    change normalRead k (c • (1:Mat2)+s • blochMatrix xi)=_
    simp [map_add,read_identity,read_bloch _ ux,smul_eq_mul]
  · change normalRead k (restMap Y (boostGram X))=_
    rw [rest_relative,HH.2]
    change normalRead k (c • (1:Mat2)+s • blochMatrix eta)=_
    simp [map_add,read_identity,read_bloch _ uy,smul_eq_mul]

private def fs (a b : Tet) (h : a<b) : Face := ⟨(a,b),h⟩
private theorem enumerate :
    (univ:Finset Face)={fs 0 1 (by decide),fs 0 2 (by decide),fs 0 3 (by decide),fs 0 4 (by decide),
      fs 1 2 (by decide),fs 1 3 (by decide),fs 1 4 (by decide),fs 2 3 (by decide),fs 2 4 (by decide),fs 3 4 (by decide)} :=
  by decide

theorem nodeSumNeighbors (a : Tet) (f : Tet→ℝ) (h : f a=0) :
    (∑ e : Face,if e.val.1=a then f e.val.2 else if e.val.2=a then f e.val.1 else 0) = ∑ b,f b := by
  rw [enumerate]
  fin_cases a <;>
    norm_num [fs,Fin.sum_univ_succ,h] at * <;> linarith

#print axioms rest_face_components
#print axioms nodeSumNeighbors
end
end LQG.SpinFoam
