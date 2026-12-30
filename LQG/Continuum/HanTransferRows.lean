import LQG.Continuum.HanTemporalBond
import LQG.Continuum.HanNoncompactGramMoments
/-! The area cutoff leaves finitely many crossing spin/occupation/magnetic
channels, while the Lorentz boosts themselves stay unbounded. The true
two-time-slice vacuum forces every individual one-layer transfer moment
to be absolutely integrable, by finite-dimensional Gram polarization. -/
noncomputable section
open Complex Finset MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar LQG.SpinFoam.LightlikePort
variable {X:Type*}[TopologicalSpace X]
structure Features (K:X→X→ℂ) where
  size:ℕ
  row:Fin size→C(X,ℂ)
  kernel:∀x y,K x y=∑i,row i x*conj (row i y)
theorem make_features {K:X→X→ℂ}(h:PD K):Nonempty (Features K):=by
  classical
  obtain ⟨I,fi,c,u,z,H⟩:=h;letI:=fi
  let v:I→C(X,ℂ):=fun i=>ContinuousMap.const X (Real.sqrt (c i):ℂ)*u i
  let a:=Fintype.equivFin I
  refine ⟨⟨Fintype.card I,fun j=>v (a.symm j),?_⟩⟩;intro x y
  rw [H,Equiv.sum_comp a.symm (fun i=>v i x*conj (v i y))]
  apply sum_congr rfl;intro i _
  simp only [v,ContinuousMap.mul_apply,ContinuousMap.const_apply,map_mul,conj_ofReal]
  have q: (Real.sqrt (c i):ℂ)*(Real.sqrt (c i):ℂ)=(c i:ℂ):=by exact_mod_cast Real.mul_self_sqrt (z i)
  rw [←q];ring
variable {S:Type*}[Fintype S][AddCommGroup S]
def oneRow (D:Fin 3→S){A:ℕ}{l g:ℝ}(F:Features (seam D A l g false))
 (a b:Fin F.size)(X:Layer S):ℂ:=spatial D A l g X*F.row a X*conj (F.row b (mirror X))
theorem physical_bond_sum (D:Fin 3→S){A:ℕ}{l g:ℝ}(F:Features (seam D A l g false))(X Y:Layer S):
 bond D A l g X Y=∑i,F.row i X*conj (F.row i (mirror Y)):=by rw [bond_seam,F.kernel]
theorem two_layer_features (D:Fin 3→S){A:ℕ}{l g:ℝ}(F:Features (seam D A l g false))(X Y:Layer S):
 sliced D A l g X Y=∑i:Fin F.size×Fin F.size,oneRow D F i.1 i.2 X*conj (oneRow D F i.1 i.2 Y):=by
  rw [build_slab,Fintype.sum_prod_type]
  have P:(∏v:S,∏j:Fin 3,crossing D A l g v j false X Y*crossing D A l g v j true Y X)=seam D A l g false X Y*seam D A l g true Y X:=by simp only [seam,Finset.prod_mul_distrib]
  have flip:seam D A l g true Y X=seam D A l g false (mirror Y) (mirror X):=(double_mirror D A l g Y X false).symm
  rw [P,flip,F.kernel,F.kernel,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _
  rw [Finset.mul_sum,Finset.mul_sum];apply sum_congr rfl;intro j _
  simp only [oneRow,map_mul,starRingEnd_self_apply]
  change _=_*(_*_*_);rw [show conj (spatial D A l g Y)=spatial D A l g Y from spatial_real ..];ring
theorem physical_rows_L1 (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false))(a b:Fin F.size):
 Integrable (oneRow D F a b) (siteMeasure S):=by
  let μ:=siteMeasure S
  letI : SigmaFinite μ:=by unfold μ siteMeasure;infer_instance
  let v:=fun j:Fin F.size×Fin F.size=>oneRow D F j.1 j.2
  have I:Integrable (Function.uncurry (sliced D A l g)) (μ.prod μ):=(assemble_law (S:=S)).integrable_comp_of_integrable (full_L1 (spacetime D) ha p g)
  have eq:Function.uncurry (sliced D A l g)=(fun z:Layer S×Layer S=>∑i,v i z.1*conj (v i z.2)):=by funext z;exact two_layer_features D F z.1 z.2
  rw [eq] at I;exact finite_features_L1 v I (a,b)
#print axioms two_layer_features
#print axioms physical_rows_L1
end LQG.Continuum.HanReflect
