import LQG.Canonical.FundamentalGrasp
import LQG.Canonical.ExtraordinaryVolume

/-! Three transverse spin-½ directions. The AL triple and its absolute
spectral square root are evaluated on a two-leg singlet with an open
fundamental leg. Unlike a gauge-invariant trivalent singlet, this *open*
intermediate state carries spin at the vertex. -/
namespace LQG.Canonical.Transverse
noncomputable section
open Matrix Finset Lightlike.SU2 LQG.Canonical.FundGrasp
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.PhysicalGraspCasimir LQG.Geometry.TetraGrasp LQG.Geometry.FluxTetrahedron
open LQG.Geometry.GeneralGraspCasimir
set_option backward.isDefEq.respectTransparency false

def frame : Fin 3→V := ![![1,0,0],![0,1,0],![0,0,1]]
def ia : Triple (Fin 3) := (0,1,2)

theorem one_grasp : actualQ halfSpin frame=grasp (geomLegs halfSpin) ia :=by
  have ht:(triples (ι:=Fin 3))={ia}:=by decide
  have ho:orientation frame ia=1 :=by norm_num [orientation,ia,frame,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  simp [actualQ,raw,ht,ho]

def sp (j:Fin 2) : Spinor := if j=0 then (1,0) else (0,1)
def coefficients (f:T) (w:Spinor) (s:Str 3) := f (sp (s 0)) (sp (s 1)) (sp (s 2)) w

theorem grasp_action (f:T) (w:Spinor) : actualQ halfSpin frame*ᵥcoefficients f w=coefficients (Q f) w :=by
  rw [one_grasp,←actual_casimir_grasp _ ia (by unfold distinct ia; decide)]
  funext s
  simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,br,Matrix.sub_mulVec,Pi.sub_apply,←Matrix.mulVec_mulVec,ia]
  simp only [fundamental_swap (n:=3) (i:=0) (j:=1) (by decide),fundamental_swap (n:=3) (i:=1) (j:=2) (by decide)]
  simp [coefficients,Q,C12,C23,Function.comp_apply,Equiv.swap_apply_def]

theorem signed_branch (t:ℝ) (ht:t^2=3) (w:Spinor) :
    actualQ halfSpin frame*ᵥcoefficients (oriented (t:ℂ)) w =
    ((t/4:ℝ):ℂ) • coefficients (oriented (t:ℂ)) w :=by
  rw [grasp_action]
  funext s
  have h: (t:ℂ)^2=3:=by exact_mod_cast ht
  simpa [coefficients] using actual_eigenvector _ h (sp (s 0)) (sp (s 1)) (sp (s 2)) w

theorem transverse_volume (κ:ℝ) (w:Spinor) :
    Vop κ halfSpin frame*ᵥcoefficients (pair 1 0) w =
    (shape κ (Real.sqrt 3/4):ℂ) • coefficients (pair 1 0) w :=by
  let r:=Real.sqrt 3
  have hr:r^2=3:=Real.sq_sqrt (by norm_num)
  have hp:=V_eigen κ halfSpin frame _ (r/4) (signed_branch _ hr w)
  have hn:=V_eigen κ halfSpin frame _ ((-r)/4) (signed_branch _ (by rw [neg_sq,hr]) w)
  have ha:shape κ ((-r)/4)=shape κ (r/4):=by simp [shape,neg_div]
  rw [ha] at hn
  have diff: coefficients (oriented (r:ℂ)) w-coefficients (oriented ((-r:ℝ):ℂ)) w = (2*(r:ℂ)) • coefficients (pair 1 0) w :=by
    funext s; simp [coefficients,oriented,pair];ring
  have vv:=congrArg₂ (fun a b:Str 3→ℂ=>a-b) hp hn
  rw [←Matrix.mulVec_sub,←smul_sub,diff,Matrix.mulVec_smul] at vv
  have hrpos: 0<r:=Real.sqrt_pos.2 (by norm_num)
  have hrne:(2*(r:ℂ))≠0:=mul_ne_zero (by norm_num) (by exact_mod_cast hrpos.ne')
  funext s
  have hs:=congrFun vv s
  simp only [Pi.smul_apply,smul_eq_mul] at hs ⊢
  exact mul_left_cancel₀ hrne (by rw [hs]; ring)

#print axioms grasp_action
#print axioms transverse_volume
end
end LQG.Canonical.Transverse
