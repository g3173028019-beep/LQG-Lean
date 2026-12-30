import LQG.Continuum.HanTwoSliceStack
/-! For every finite temporal translation group, reduce the actual
four-dimensional source to nearest-time-layer Boltzmann factors. The
matrix element contains both Lorentz wedges at each actual space link;
it is not treated as a real symmetric single-site fictional kernel. -/
noncomputable section
open Finset Matrix Complex
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar BoostRadial BoostJet HanFace LQG.SpinFoam
variable {S T:Type*}[Fintype S][AddCommGroup S][Fintype T][AddCommGroup T]
def directions (D:Fin 3→S)(e:T):Axis→S×T:=Fin.lastCases (0,e) (fun j=>(D j,0))
def sectionAt (Z:CubeStar.Field (S×T))(t:T):Layer S:=fun a=>Z (a,t)
theorem time_offsets (D:Fin 3→S)(e:T)(j:Fin 3):siteStep (directions D e) (tx j)=![(0,0),(D j,0),(D j,e),(0,e)]:=by
  have q:directions D e (3:Axis)=(0,e):=rfl
  have i:directions D e j.castSucc=(D j,0):=Fin.lastCases_castSucc ..
  rw [siteStep,(tx_axes j).1,(tx_axes j).2,q,i];simp only [Prod.mk_add_mk,add_zero,zero_add];rfl
theorem space_offsets (D:Fin 3→S)(e:T)(j:Fin 3)(k:Fin 4):
 siteStep (directions D e) (sx j) k=(siteStep (base D) (sx j) k,0):=by
  fin_cases j <;> fin_cases k <;> simp [siteStep,sx,firstAxis,secondAxis,base,directions,Prod.mk_add_mk] <;> first | rfl | exact Prod.ext rfl (zero_add (0:T))
theorem space_section (D:Fin 3→S)(e:T)(A:ℕ)(l g:ℝ)(a:S)(t:T)(j:Fin 3)(Z:CubeStar.Field (S×T)):
 microFace (directions D e) A l g (a,t) (sx j) (pinned Z) 1=sFace D A l g a j (sectionAt Z t):=by
  apply congrArg (observe A l);funext i
  simp only [readSpin,ringWord,pure_factor,space_offsets,Prod.mk_add_mk,add_zero,sectionAt]
theorem time_section (D:Fin 3→S)(e:T)(A:ℕ)(l g:ℝ)(a:S)(t:T)(j:Fin 3)(Z:CubeStar.Field (S×T)):
 microFace (directions D e) A l g (a,t) (tx j) (pinned Z) 1=
 microFace (spacetime D) A l g (a,0) (tx j) (pinned (pairField (sectionAt Z t) (sectionAt Z (t+e)))) 1:=by
  apply congrArg (observe A l);funext i
  simp only [readSpin,ringWord,pure_factor,time_offsets,time_shift,show (3:Fin 4)=(2:Fin 3).succ by rfl,show (2:Fin 4)=(1:Fin 3).succ by rfl,show (2:Fin 3)=(1:Fin 2).succ by rfl,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.head_cons,Prod.mk_add_mk,add_zero,zero_add,pairField,sectionAt,one_ne_zero,ite_false,ite_true]
def bond (D:Fin 3→S)(A:ℕ)(l g:ℝ)(X Y:Layer S):ℂ:=∏a:S,∏j:Fin 3,microFace (spacetime D) A l g (a,0) (tx j) (pinned (pairField X Y)) 1
theorem orbit_action (D:Fin 3→S)(e:T)(A:ℕ)(l g:ℝ)(Z:CubeStar.Field (S×T)):
 fullModel (directions D e) A l g Z=∏t:T,(spatial D A l g (sectionAt Z t)*bond D A l g (sectionAt Z t) (sectionAt Z (t+e))):=by
  unfold fullModel microModel;rw [Fintype.prod_prod_type,Finset.prod_comm]
  apply prod_congr rfl;intro t _
  simp only [split_planes]
  simp_rw [space_section,time_section]
  simp only [spatial,bond,sFace,Finset.prod_mul_distrib]
#print axioms orbit_action
end LQG.Continuum.HanReflect
