import LQG.Continuum.HanOneStepHaarFibers
import LQG.Continuum.HanTransferRows
/-! Source-side dependence of the measured one-step seam. Every Gram
factorization, not only a chosen basis of channels, is insensitive to the
opposite temporal half-frame. The spatial interaction uses neither half. -/
noncomputable section
open Complex Finset MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar LQG.SpinFoam LQG.SpinFoam.Magnetic
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem feature_fiber {X:Type*}[TopologicalSpace X]{K:X→X→ℂ}(F:Features K){x y:X}(h:∀z,K x z=K y z)(i:Fin F.size):
 F.row i x=F.row i y:=by
  let d:=fun i=>F.row i x-F.row i y
  have g(j:Fin F.size):(normSq (d j):ℂ)=F.row j x*conj (F.row j x)-F.row j y*conj (F.row j x)-
    (F.row j x*conj (F.row j y)-F.row j y*conj (F.row j y)):=by rw [←Complex.mul_conj];simp only [d,map_sub];ring
  have Zc:(∑j:Fin F.size,(normSq (d j):ℂ))=0:=by
    simp only [g,Finset.sum_sub_distrib,←F.kernel,h x,h y,sub_self]
  have Z:(∑j:Fin F.size,normSq (d j))=0:=by exact_mod_cast Zc
  have zero:=((Finset.sum_eq_zero_iff_of_nonneg (fun j _=>normSq_nonneg (d j))).mp Z i (mem_univ _))
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp zero)
private theorem fixed_slot (s:SpatialData S)(u v v':TimeData S)(a:S)(j:Fin 3)(b:Bool):
 pin (buildLayer s u v a) (half j.castSucc b)=pin (buildLayer s u v' a) (half j.castSucc b):=by fin_cases j <;>cases b <;>simp only [buildLayer,mergeSite,seven_entry] <;>rfl
theorem side_source (D:Fin 3→S)(g:ℝ)(n:ℕ)(j:Fin 3)(a:S)(s:SpatialData S)(u v:TimeData S):
 side D g n j a false (buildLayer s u v)=side D g n j a false (buildLayer s u 1):=by
  unfold side matAt
  rw [fixed_slot s u v 1 a j false,fixed_slot s u v 1 (a+D j) j true]
  simp only [buildLayer,mergeSite,seven_entry] <;>rfl
theorem feature_source (D:Fin 3→S){A:ℕ}{l g:ℝ}(F:Features (seam D A l g false))(s:SpatialData S)(u v:TimeData S)(i:Fin F.size):
 F.row i (buildLayer s u v)=F.row i (buildLayer s u 1):=by
  apply feature_fiber;intro z;unfold seam crossing;simp only [side_source D g _ _ _ s u v]
private theorem fixed_corner (s:SpatialData S)(u v:TimeData S)(a:S)(j:Fin 3)(k:Fin 4):
 matAt g n (buildLayer s u v a) (CubeStar.corner (sx j) k).1 (CubeStar.corner (sx j) k).2=
 matAt g n (buildLayer s 1 1 a) (CubeStar.corner (sx j) k).1 (CubeStar.corner (sx j) k).2:=by fin_cases j <;>fin_cases k <;>simp only [buildLayer,mergeSite,seven_entry,matAt] <;>rfl
theorem spatial_source (D:Fin 3→S)(A:ℕ)(l g:ℝ)(s:SpatialData S)(u v:TimeData S):
 spatial D A l g (buildLayer s u v)=spatial D A l g (buildLayer s 1 1):=by
  simp only [spatial,microFace,readSpin,ringWord,pure_factor,fixed_corner s u v]
#print axioms feature_source
#print axioms spatial_source
end LQG.Continuum.HanReflect
