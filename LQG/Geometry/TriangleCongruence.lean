import LQG.Geometry.FaceMetricFromFlux
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace LQG.Geometry.TriangleCongruence
noncomputable section
open Matrix
open LQG.Geometry.FluxTetrahedron LQG.Geometry.FaceMetricFromFlux

def frame (u v:V) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j=>![u i,v i,(u ⨯₃ v) i] j

theorem frame_gram (u v:V) :
    (frame u v)ᵀ*frame u v =
      !![u⬝ᵥu,u⬝ᵥv,0;u⬝ᵥv,v⬝ᵥv,0;0,0,(u⬝ᵥu)*(v⬝ᵥv)-(u⬝ᵥv)^2] := by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [frame,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_three,
      cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail,Function.swap] <;> ring

theorem frame_det (u v:V) : (frame u v).det=(u⬝ᵥu)*(v⬝ᵥv)-(u⬝ᵥv)^2 := by
  rw [Matrix.det_fin_three]
  simp [frame,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  ring

theorem frame_invertible (u v:V) (h:u ⨯₃ v≠0) : IsUnit (frame u v).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  apply h
  apply dotProduct_self_eq_zero.mp
  rw [cross_dot_cross,dotProduct_comm v u,←pow_two,←frame_det,hz]

def SOmatch (u v a b:V) : Prop :=
  ∃ O:Matrix (Fin 3) (Fin 3) ℝ, Oᵀ*O=1 ∧ O.det=1 ∧ O*ᵥu=a ∧ O*ᵥv=b

theorem gram_implies_rotation (u v a b:V) (hn:u ⨯₃ v≠0) (hs:gram u v=gram a b) : SOmatch u v a b := by
  have h1 : u⬝ᵥu=a⬝ᵥa := congrArg Prod.fst hs
  have h2 : v⬝ᵥv=b⬝ᵥb := congrArg (fun g=>g.2.1) hs
  have h3 : u⬝ᵥv=a⬝ᵥb := congrArg (fun g=>g.2.2) hs
  let A:=frame u v
  let B:=frame a b
  let O:=B*A⁻¹
  have hA : IsUnit A.det := frame_invertible u v hn
  have hG : Aᵀ*A=Bᵀ*B := by
    change (frame u v)ᵀ*frame u v=(frame a b)ᵀ*frame a b
    rw [frame_gram,frame_gram,h1,h2,h3]
  have hD : B.det=A.det := by simp [B,A,frame_det,h1,h2,h3]
  have ho : Oᵀ*O=1 := by
    calc
      _ = (A⁻¹)ᵀ*(Bᵀ*B)*A⁻¹ := by simp [O,transpose_mul,Matrix.mul_assoc]
      _ = (A*A⁻¹)ᵀ*(A*A⁻¹) := by rw [←hG]; simp [transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [mul_nonsing_inv _ hA]; simp
  have hd : O.det=1 := by
    dsimp only [O]
    rw [det_mul,hD,mul_comm]
    exact det_nonsing_inv_mul_det _ hA
  have hprod : O*A=B := by dsimp only [O]; rw [Matrix.mul_assoc,nonsing_inv_mul _ hA,Matrix.mul_one]
  refine ⟨O,ho,hd,?_,?_⟩
  · funext i
    have hi := congrArg (fun M:Matrix (Fin 3) (Fin 3) ℝ=>M i 0) hprod
    simpa [A,B,frame,Matrix.mul_apply,Matrix.mulVec,dotProduct] using hi
  · funext i
    have hi := congrArg (fun M:Matrix (Fin 3) (Fin 3) ℝ=>M i 1) hprod
    simpa [A,B,frame,Matrix.mul_apply,Matrix.mulVec,dotProduct] using hi

theorem rotation_preserves_dot (O:Matrix (Fin 3) (Fin 3) ℝ) (h:Oᵀ*O=1) (u v:V) :
    (O*ᵥu)⬝ᵥ(O*ᵥv)=u⬝ᵥv := by
  rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,h,one_mulVec]

theorem rotation_implies_gram (u v a b:V) (h:SOmatch u v a b) : gram u v=gram a b := by
  obtain ⟨O,ho,hd,rfl,rfl⟩:=h
  simp [gram,rotation_preserves_dot O ho]

theorem exact_face_match (u v a b:V) (hn:u ⨯₃ v≠0) :
    edgeSquares u v=edgeSquares a b ↔ SOmatch u v a b :=
  (gram_iff_edges u v a b).symm.trans ⟨gram_implies_rotation u v a b hn,rotation_implies_gram u v a b⟩

theorem flux_match_rotation (u v w a b c:V) (hj:jac u v w≠0) (hk:jac a b c≠0)
    (hn:u ⨯₃ v≠0) :
    fluxGram (face v w) (face w u) (face u v)=fluxGram (face b c) (face c a) (face a b) ↔
      SOmatch u v a b :=
  (flux_match_iff_edges u v w a b c hj hk).trans (exact_face_match u v a b hn)

theorem tetra_nondegenerate_face (u v w:V) (hj:jac u v w≠0) : u ⨯₃ v≠0 := by
  intro hz
  apply hj
  rw [cyclic_jac w u v]
  simp [jac,hz]

#print axioms frame_det
#print axioms gram_implies_rotation
#print axioms exact_face_match
#print axioms flux_match_rotation
#print axioms tetra_nondegenerate_face
end
end LQG.Geometry.TriangleCongruence
