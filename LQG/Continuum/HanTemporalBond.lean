import LQG.Continuum.HanArbitraryTimeCycle
import LQG.Continuum.HanReflectionObservables
/-! The physical nearest-layer transfer is reflected Hermitian, not
assumed pointwise nonnegative. The two kinds of actual seam carry
distinct past/future matrices and are each finite Gram kernels. -/
noncomputable section
open Finset Matrix Complex MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar BoostRadial HanFace
variable {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
theorem gram_pull {K:X→X→ℂ}(h:PD K)(u:Y→X)(c:Continuous u):PD (fun x y=>K (u x) (u y)):=by
  obtain ⟨I,fi,w,v,p,H⟩:=h;letI:=fi
  exact ⟨I,fi,w,fun i=>⟨fun y=>v i (u y),(v i).continuous.comp c⟩,p,fun x y=>H (u x) (u y)⟩
theorem gram_herm {K:X→X→ℂ}(h:PD K)(x y:X):conj (K x y)=K y x:=by
  obtain ⟨I,fi,w,v,p,H⟩:=h;letI:=fi
  rw [H x y,H y x,map_sum];apply sum_congr rfl;intro i _
  simp only [map_mul,conj_ofReal,starRingEnd_self_apply];ring
theorem gram_cont {K:X→X→ℂ}(h:PD K):Continuous (Function.uncurry K):=by
  obtain ⟨I,fi,w,v,p,H⟩:=h;letI:=fi
  have e:Function.uncurry K=(fun z:X×X=>∑i,(w i:ℂ)*v i z.1*conj (v i z.2)):=by funext z;exact H z.1 z.2
  rw [e];apply continuous_finsetSum;intro i _
  exact ((v i).continuous.comp continuous_fst).const_mul (w i:ℂ) |>.mul (continuous_conj.comp ((v i).continuous.comp continuous_snd))
variable {S:Type*}[Fintype S][AddCommGroup S]
def seam (D:Fin 3→S)(A:ℕ)(l g:ℝ)(b:Bool)(X Y:Layer S):ℂ:=∏a:S,∏j:Fin 3,crossing D A l g a j b X Y
theorem seam_PD (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(b:Bool):PD (seam D A l g b):=
 product_PD univ _ (fun a _=>product_PD univ _ (fun j _=>crossing_gram D ha p g a j b))
theorem bond_seam (D:Fin 3→S)(A:ℕ)(l g:ℝ)(X Y:Layer S):bond D A l g X Y=seam D A l g false X (mirror Y):=by
  unfold bond seam;apply prod_congr rfl;intro a _;apply prod_congr rfl;intro j _
  simpa only [mirror_involutive] using time0 D A l g a j X (mirror Y)
theorem double_mirror (D:Fin 3→S)(A:ℕ)(l g:ℝ)(X Y:Layer S)(b:Bool):seam D A l g b (mirror X) (mirror Y)=seam D A l g (!b) X Y:=by
  simp only [seam,crossing,side_flip]
theorem bond_real (D:Fin 3→S)(A:ℕ)(l g:ℝ)(X Y:Layer S):conj (bond D A l g X Y)=bond D A l g X Y:=by
  simp only [bond,map_prod,actual_face_real]
theorem bond_reverse (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(X Y:Layer S):
 bond D A l g (mirror Y) (mirror X)=bond D A l g X Y:=by
  rw [bond_seam,mirror_involutive,←gram_herm (seam_PD D ha p g false) X (mirror Y),←bond_seam,bond_real]
theorem spatial_mirror (D:Fin 3→S)(A:ℕ)(l g:ℝ)(X:Layer S):spatial D A l g (mirror X)=spatial D A l g X:=by
  change (∏a:S,∏j:Fin 3,sFace D A l g a j (mirror X))=∏a:S,∏j:Fin 3,sFace D A l g a j X
  simp only [sFace_mirror]
theorem mirror_cont:Continuous (mirror (S:=S)):=continuous_pi (fun a=>continuous_pi (fun i=>(continuous_apply (revSlot i)).comp (continuous_apply a)))
theorem bond_cont (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ):
 Continuous (Function.uncurry (bond D A l g)):=by
  have e:Function.uncurry (bond D A l g)=Function.uncurry (seam D A l g false) ∘(fun z=>(z.1,mirror z.2)):=by funext z;exact bond_seam ..
  rw [e];exact (gram_cont (seam_PD D ha p g false)).comp (continuous_fst.prodMk (mirror_cont.comp continuous_snd))
#print axioms bond_reverse
#print axioms bond_cont
end LQG.Continuum.HanReflect
