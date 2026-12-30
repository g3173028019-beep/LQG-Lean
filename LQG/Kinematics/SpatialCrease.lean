import LQG.Kinematics.HingeAutomorphism
/-! A non-affine, piecewise-linear spatial homeomorphism actually covered
by the AL unitarity theorem: (x,y,z) ↦ (x,y,z+a max(x,0)). It bends
crossing polygonal edges into two straight segments. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Hinge.Crease
open Surface Matrix
set_option backward.isDefEq.respectTransparency false

def plane : Plane := (LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 0).toAffineMap
@[simp] theorem plane_val (x:Point) : plane x=x 0 := rfl
def shear (a:ℝ) (x:Point) : Point := ![x 0,x 1,x 2+a*x 0]
def linear (a:ℝ) : Point≃ₗ[ℝ]Point where
  toFun := shear a
  invFun := shear (-a)
  left_inv x := by ext i; fin_cases i <;> simp [shear] <;> ring
  right_inv x := by ext i; fin_cases i <;> simp [shear] <;> ring
  map_add' x y := by ext i; fin_cases i <;> simp [shear,Pi.add_apply] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [shear,Pi.smul_apply] <;> ring
def bend (a:ℝ) : Hinge.Bend plane where
  motion := (linear a).toAffineEquiv
  height x := rfl
  fixed x zero := by
    change x 0=0 at zero
    change shear a x=x; ext i; fin_cases i <;> simp [shear,zero]

theorem actual (a:ℝ) (x:Point) : (bend a).points x=![x 0,x 1,x 2+a*max (x 0) 0] := by
  by_cases p:0<x 0
  · simp [Hinge.Bend.points,plane_val,p,max_eq_left p.le,bend,linear,shear]
  · rw [Hinge.Bend.points,ite_eq_right (show ¬0<plane x from p),max_eq_right (le_of_not_gt p)]
    ext i; fin_cases i <;> simp
theorem continuous_points (a:ℝ) : Continuous (bend a).points := by
  apply continuous_pi; intro i
  simp only [actual]; fin_cases i <;> simp <;> fun_prop
theorem inverse_points (a:ℝ) (x:Point) : (bend (-a)).points ((bend a).points x)=x := by
  rw [actual,actual]; ext i; fin_cases i <;> simp <;> ring
def homeo (a:ℝ) : Point≃ₜPoint where
  toFun := (bend a).points
  invFun := (bend (-a)).points
  left_inv := inverse_points a
  right_inv x := by simpa only [neg_neg] using inverse_points (-a) x
  continuous_toFun := continuous_points a
  continuous_invFun := continuous_points (-a)

theorem not_affine {a:ℝ} (nz:a≠0) :
    ¬∃f:Point→ᵃ[ℝ]Point,∀x,f x=(bend a).points x := by
  rintro ⟨f,h⟩
  let p : Point := ![1,0,0]
  have line := f.apply_lineMap (0:Point) p (-1)
  simp only [h,actual,AffineMap.lineMap_apply_module',Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at line
  have e := congrFun line 2
  norm_num [p,Pi.add_apply,Pi.smul_apply,Pi.sub_apply] at e
  exact nz (by linarith)

#print axioms homeo
#print axioms not_affine
#print axioms Hinge.Bend.unitary
end LQG.Kinematics.Graph.PL.Hinge.Crease
