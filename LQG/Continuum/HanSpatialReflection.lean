import LQG.Continuum.HanLorentzTimeReflection
/-! Ordinary spatial plaquettes live in one layer. Mirroring the two *time*
half-frames fixes all spatial factors and exchanges future and past
matrices. The compact half-frames are not silently identified. -/
noncomputable section
open Finset Matrix Complex
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar BoostRadial BoostJet LQG.SpinFoam LQG.SpinFoam.Magnetic
variable {S:Type*}[Fintype S][AddCommGroup S]
def revHalf:Half≃Half:=Equiv.swap 6 7
def revSlot:Fin 7≃Fin 7:=Equiv.swap 5 6
def mirror (Y:Layer S):Layer S:=fun a i=>Y a (revSlot i)
theorem pin_reflect (Y:Layer S)(a:S)(h:Half):pin (mirror Y a) h=pin (Y a) (revHalf h):=by fin_cases h <;>rfl
theorem space_fixed (j:Fin 3)(b:Bool):revHalf (half j.castSucc b)=half j.castSucc b:=by fin_cases j <;>cases b <;>decide
theorem time_flips (b:Bool):revHalf (half 3 b)=half 3 (!b):=by cases b <;>decide
theorem side_flip (D:Fin 3→S)(g:ℝ)(n:ℕ)(j:Fin 3)(a:S)(b:Bool)(Y:Layer S):
 side D g n j a b (mirror Y)=side D g n j a (!b) Y:=by simp only [side,matAt,pin_reflect,space_fixed,time_flips]
def sx:Fin 3→Plane:=![0,1,3]
def base (D:Fin 3→S):Axis→S:=Fin.lastCases 0 D
theorem spatial_step (D:Fin 3→S)(j:Fin 3)(k:Fin 4):
 siteStep (spacetime D) (sx j) k=(siteStep (base D) (sx j) k,0):=by
  fin_cases j <;> fin_cases k <;> simp [siteStep,sx,firstAxis,secondAxis,base,spacetime,Prod.mk_add_mk] <;>rfl
theorem spatial_endpoints (j:Fin 3)(k:Fin 4):
 revHalf (CubeStar.corner (sx j) k).1=(CubeStar.corner (sx j) k).1 ∧
 revHalf (CubeStar.corner (sx j) k).2=(CubeStar.corner (sx j) k).2:=by fin_cases j <;>fin_cases k <;> decide
theorem spatial_read (D:Fin 3→S)(g:ℝ)(n:ℕ)(j:Fin 3)(a:S)(t:ZMod 2)(Z:CubeStar.Field (pairV S)):
 readSpin (spacetime D) (a,t) (sx j) n g (pinned Z) 1=readSpin (base D) a (sx j) n g (pinned (layer Z t)) 1:=by
  simp only [readSpin,ringWord,pure_factor,spatial_step,Prod.mk_add_mk,add_zero,layer]
theorem spatial_reflect (D:Fin 3→S)(g:ℝ)(n:ℕ)(j:Fin 3)(a:S)(Y:Layer S):
 readSpin (base D) a (sx j) n g (pinned (mirror Y)) 1=readSpin (base D) a (sx j) n g (pinned Y) 1:=by
  simp only [readSpin,ringWord,pure_factor,matAt,pin_reflect,(spatial_endpoints _ _).1,(spatial_endpoints _ _).2]
def spatial (D:Fin 3→S)(A:ℕ)(l g:ℝ)(Y:Layer S):ℂ:=
 ∏a:S,∏j:Fin 3,microFace (base D) A l g a (sx j) (pinned Y) 1
theorem spatial_real (D:Fin 3→S)(A:ℕ)(l g:ℝ)(Y:Layer S):star (spatial D A l g Y)=spatial D A l g Y:=by
  change (starRingEnd ℂ) _=_;simp only [spatial,map_prod,actual_face_real]
theorem spatial_cont (D:Fin 3→S)(A:ℕ)(l g:ℝ):Continuous (spatial D A l g):=by
  apply continuous_finsetProd;intro a _;apply continuous_finsetProd;intro j _;unfold microFace observe
  apply Continuous.div_const;apply continuous_finsetSum;intro N _;apply Continuous.const_mul;apply continuous_finsetProd;intro i _
  apply Continuous.pow;apply Continuous.div_const;apply Continuous.matrix_trace
  exact (factor_cont (base D) g _ a (sx j) 0).matrix_mul ((factor_cont (base D) g _ a (sx j) 1).matrix_mul
    ((factor_cont (base D) g _ a (sx j) 2).matrix_mul (factor_cont (base D) g _ a (sx j) 3)))
#print axioms side_flip
#print axioms spatial_read
#print axioms spatial_reflect
end LQG.Continuum.HanReflect
