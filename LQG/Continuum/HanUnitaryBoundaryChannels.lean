import LQG.Continuum.HanMicroscopicTransferMatrix
import Mathlib.Analysis.Matrix.Spectrum
/-! Rotate the actual measurable seam features by a unitary basis change.
The signed microscopic transfer matrix is thereby conjugated under its
true noncompact integral; no spectral sign is built into the rotation. -/
noncomputable section
open Matrix Unitary Complex MeasureTheory Finset
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
variable {J:Type*}[Fintype J][DecidableEq J]
theorem channel_isometry (U:unitary (Matrix J J ℂ))(x y:J→ℂ):
 (∑i,((U:Matrix J J ℂ)*ᵥx) i*conj (((U:Matrix J J ℂ)*ᵥy) i))=∑i,x i*conj (y i):=by
  let A:Matrix J J ℂ:=U
  have e:star (A*ᵥy) ⬝ᵥ(A*ᵥx)=star y ⬝ᵥx:=by
    rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
    change (star y ᵥ*((star (U:Matrix J J ℂ))*(U:Matrix J J ℂ))) ⬝ᵥ x=_
    rw [Unitary.coe_star_mul_self,Matrix.vecMul_one]
  simpa only [A,dotProduct,Pi.star_apply,starRingEnd_apply,mul_comm] using e
def rotateFeatures {X:Type*}[TopologicalSpace X]{K:X→X→ℂ}(F:Features K)
 (U:unitary (Matrix (Fin F.size) (Fin F.size) ℂ)):Features K where
 size:=F.size
 row i:=⟨fun x=>(U.val*ᵥ(fun a=>F.row a x)) i,by change Continuous (fun x=>∑a,U.val i a*F.row a x);exact continuous_finsetSum _ (fun a _=>(F.row a).continuous.const_mul _)⟩
 kernel x y:=(F.kernel x y).trans (channel_isometry U (fun a=>F.row a x) (fun a=>F.row a y)).symm
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem rotate_integral (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false))
 (U:unitary (Matrix (Fin F.size) (Fin F.size) ℂ)):
 transferMatrix D (rotateFeatures F U)=U.val*transferMatrix D F*U.valᴴ:=by
  have e(i j:Fin F.size)(x:Layer S):
   oneRow D (rotateFeatures F U) i j x=∑k,∑a,U.val i a*oneRow D F a k x*conj (U.val j k):=by
    change (spatial D A l g x*(U.val*ᵥ(fun a=>F.row a x)) i*conj ((U.val*ᵥ(fun a=>F.row a (mirror x))) j))=_
    simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,map_sum,map_mul]
    apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro a _;unfold oneRow;ring
  apply Matrix.ext;intro i j
  change (∫x,oneRow D (rotateFeatures F U) i j x ∂CubeStar.siteMeasure S)=_
  simp_rw [e i j]
  have I(a k:Fin F.size):Integrable (fun x=>U.val i a*oneRow D F a k x*conj (U.val j k)) (CubeStar.siteMeasure S):=((physical_rows_L1 D ha p g F a k).const_mul _).mul_const _
  rw [integral_finsetSum _ (fun k _=>integrable_finsetSum _ (fun a _=>I a k))]
  simp_rw [integral_finsetSum _ (fun a _=>I a _),integral_mul_const,integral_const_mul]
  change (∑k,∑a,U.val i a*(∫x,oneRow D F a k x ∂CubeStar.siteMeasure S)*conj (U.val j k))=∑k,(∑a,U.val i a*(∫x,oneRow D F a k x ∂CubeStar.siteMeasure S))*star (U.val j k)
  simp only [Finset.sum_mul,starRingEnd_apply]
#print axioms channel_isometry
#print axioms rotate_integral
end LQG.Continuum.HanReflect
