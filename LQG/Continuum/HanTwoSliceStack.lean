import LQG.Continuum.HanSpatialReflection
import LQG.Continuum.HanCrossingGram
/-! Complete reflection factorization of a periodic two-time-slice 4D
spin-foam stack. The second time boundary is not omitted, and the two
spatial source weights are not replaced by their moduli. -/
noncomputable section
open Finset Matrix Complex
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar BoostRadial BoostJet HanFace LQG.SpinFoam
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem split_planes (f:Plane→ℂ):(∏d,f d)=(∏j:Fin 3,f (sx j))*(∏j:Fin 3,f (tx j)):=by
  simp only [Fin.prod_univ_succ,Finset.prod_empty,Fin.prod_univ_zero,mul_one]
  change f 0*(f 1*(f 2*(f 3*(f 4*f 5))))=(f 0*(f 1*f 3))*(f 2*(f 4*f 5))
  ring
theorem two_periods (f:ZMod 2→ℂ):(∏t,f t)=f 0*f 1:=by exact Fin.prod_univ_two _
theorem layer0 (X Y:Layer S):layer (pairField X Y) 0=X:=by funext a;simp [layer,pairField]
theorem layer1 (X Y:Layer S):layer (pairField X Y) 1=Y:=by funext a;simp [layer,pairField]
def sFace (D:Fin 3→S)(A:ℕ)(l g:ℝ)(v:S)(j:Fin 3)(X:Layer S):ℂ:=microFace (base D) A l g v (sx j) (pinned X) 1
theorem spatial_face_layer (D:Fin 3→S)(A:ℕ)(l g:ℝ)(v:S)(j:Fin 3)(t:ZMod 2)(Z:CubeStar.Field (pairV S)):
 microFace (spacetime D) A l g (v,t) (sx j) (pinned Z) 1=sFace D A l g v j (layer Z t):=by
  apply congrArg (observe A l);funext i;exact spatial_read D g (i.val+1) j v t Z
theorem sFace_mirror (D:Fin 3→S)(A:ℕ)(l g:ℝ)(v:S)(j:Fin 3)(Y:Layer S):sFace D A l g v j (mirror Y)=sFace D A l g v j Y:=by
  apply congrArg (observe A l);funext i;exact spatial_reflect D g (i.val+1) j v Y
theorem time0 (D:Fin 3→S)(A:ℕ)(l g:ℝ)(v:S)(j:Fin 3)(X Y:Layer S):
 microFace (spacetime D) A l g (v,0) (tx j) (pinned (pairField X (mirror Y))) 1=crossing D A l g v j false X Y:=by
  apply congrArg (observe A l);funext i
  change readSpin _ _ _ _ _ _ _=_
  rw [split_time_square,zero_add,layer0,layer1,side_flip];rfl
theorem time1 (D:Fin 3→S)(A:ℕ)(l g:ℝ)(v:S)(j:Fin 3)(X Y:Layer S):
 microFace (spacetime D) A l g (v,1) (tx j) (pinned (pairField X (mirror Y))) 1=crossing D A l g v j true Y X:=by
  apply congrArg (observe A l);funext i
  change readSpin _ _ _ _ _ _ _=_
  rw [split_time_square,show (1:ZMod 2)+1=0 by decide,layer1,layer0,side_flip];rfl
def sliced (D:Fin 3→S)(A:ℕ)(l g:ℝ)(X Y:Layer S):ℂ:=fullModel (spacetime D) A l g (pairField X (mirror Y))
theorem build_slab (D:Fin 3→S)(A:ℕ)(l g:ℝ)(X Y:Layer S):
 sliced D A l g X Y=spatial D A l g X*spatial D A l g Y*
  ∏v:S,∏j:Fin 3,(crossing D A l g v j false X Y*crossing D A l g v j true Y X):=by
  calc _=∏a:S,((∏j:Fin 3,sFace D A l g a j X)*(∏j:Fin 3,crossing D A l g a j false X Y)*
                 ((∏j:Fin 3,sFace D A l g a j Y)*(∏j:Fin 3,crossing D A l g a j true Y X))):=by
         unfold sliced fullModel microModel
         rw [Fintype.prod_prod_type];apply prod_congr rfl;intro a _
         rw [two_periods]
         simp only [split_planes]
         simp_rw [spatial_face_layer,layer0,layer1,sFace_mirror,time0,time1]
       _=_:=by simp only [spatial,sFace,Finset.prod_mul_distrib];ac_rfl
theorem slab_gram (D:Fin 3→S){A:ℕ}(ha:3 ≤ A){l:ℝ}(p:0<l)(g:ℝ):PD (sliced D A l g):=by
  let w:C(Layer S,ℂ):=⟨spatial D A l g,spatial_cont D A l g⟩
  have U:PD (fun X Y=>spatial D A l g X*spatial D A l g Y):=by
    have e:(fun X Y=>spatial D A l g X*spatial D A l g Y)=(fun X Y=>w X*conj (w Y)):=by funext X Y;exact congrArg (HMul.hMul (spatial D A l g X)) (spatial_real D A l g Y).symm
    rw [e];exact atom w
  have K:=product_PD univ (fun a X Y=>∏j:Fin 3,(crossing D A l g a j false X Y*crossing D A l g a j true Y X)) (fun a _=>
    product_PD univ _ (fun j _=>mul_PD (crossing_gram D ha p g a j false) (flip_PD (crossing_gram D ha p g a j true))))
  have e:sliced D A l g=(fun X Y=>spatial D A l g X*spatial D A l g Y*∏a:S,∏j:Fin 3,(crossing D A l g a j false X Y*crossing D A l g a j true Y X)):=by funext X Y;exact build_slab .. 
  rw [e];exact mul_PD U K
#print axioms build_slab
#print axioms slab_gram
end LQG.Continuum.HanReflect
