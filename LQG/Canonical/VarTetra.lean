import LQG.Geometry.FluxTetrahedron

/-! A nondegenerate tetrahedral edge star in an orthonormal Riemann normal
frame. Every triple of outgoing rays is independent. The child rays
form an upward cone around the displaced edge and stay GR for every
positive regulator. Physical motivation: M. Varadarajan 2205.10779v2,
§2.3, eq. (2.26). -/
namespace LQG.Canonical.VarTetra
noncomputable section
open Matrix Finset LQG.Geometry.FluxTetrahedron
set_option backward.isDefEq.respectTransparency false
abbrev E:=Fin 4
def rawDir : E→V := ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]
def scale : ℝ:=(Real.sqrt 3)⁻¹
def edge (i:E):V:=scale • rawDir i
theorem scale_pos:0<scale:=by unfold scale;positivity
theorem scale_sq:scale^2=1/3:=by unfold scale;rw [inv_pow,Real.sq_sqrt (by norm_num)];norm_num
theorem raw_inner (i j:E):rawDir i ⬝ᵥ rawDir j=if i=j then 3 else -1:=by
  fin_cases i <;> fin_cases j <;> norm_num [rawDir,Fin.sum_univ_three,dotProduct]
theorem inner (i j:E):edge i ⬝ᵥ edge j=if i=j then 1 else -(1/3:ℝ):=by
  simp only [edge,smul_dotProduct,dotProduct_smul,smul_eq_mul,raw_inner]
  split_ifs <;> nlinarith [scale_sq]
theorem zero_sum (a:Fin 3): ∑i:Fin 4,edge i a=0:=by
  fin_cases a <;> simp [edge,rawDir,Fin.sum_univ_four];all_goals ring
theorem tight (a b:Fin 3):∑i:Fin 4,edge i a*edge i b=if a=b then (4:ℝ)/3 else 0:=by
  fin_cases a <;> fin_cases b <;> simp [edge,rawDir,Fin.sum_univ_four] <;> nlinarith [scale_sq]

def rawCone (d:ℝ) (i j:E):V:=if i=j then rawDir i else rawDir i+d • (rawDir j+(1/3:ℝ) • rawDir i)
def coneScale (ε:ℝ):ℝ:=Real.sqrt (1+(8/9:ℝ)*ε^4)
def child (ε:ℝ) (i j:E):V:=(if i=j then scale else scale/coneScale ε) • rawCone (ε^2) i j
theorem cone_pos (ε:ℝ):0<coneScale ε:=by unfold coneScale;positivity
theorem cone_zero:coneScale 0=1:=by norm_num [coneScale]
theorem cone_sq (ε:ℝ):(coneScale ε)^2=1+8/9*ε^4:=Real.sq_sqrt (by positivity)
theorem child_formula (ε:ℝ) (i j:E):child ε i j=if i=j then edge i else
  (coneScale ε)⁻¹ • (edge i+ε^2 • (edge j+(1/3:ℝ) • edge i)):=by
  by_cases h:i=j
  · simp [child,rawCone,h,edge]
  · ext a;simp [child,rawCone,h,edge,div_eq_inv_mul];ring

theorem child_unit (ε:ℝ) (i j:E):child ε i j ⬝ᵥ child ε i j=1:=by
  rw [child_formula]
  split_ifs with h
  · simp [inner]
  · have hu:=cone_sq ε
    simp only [smul_dotProduct,dotProduct_smul,add_dotProduct,dotProduct_add,smul_eq_mul,inner,
       if_neg h,if_neg (Ne.symm h),ite_true,ite_false,eq_self]
    field_simp [(cone_pos ε).ne'];nlinarith [hu]

theorem raw_cone_det (d:ℝ) (i a b c:E) (hab:a<b) (hbc:b<c):
    (jac (rawCone d i a) (rawCone d i b) (rawCone d i c))^2 =
    if i=a ∨ i=b ∨ i=c then 16*d^4 else 144*d^4 :=by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num at hab <;> norm_num at hbc
  all_goals fin_cases i <;> norm_num [rawCone,rawDir,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem jac_scaled (a b c:ℝ) (u v w:V):jac (a •u) (b •v) (c •w)=a*b*c*jac u v w:=by
  simp [jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail];ring

theorem child_GR (ε:ℝ) (hε:0<ε) (i a b c:E) (hab:a<b) (hbc:b<c):
    jac (child ε i a) (child ε i b) (child ε i c)≠0:=by
  have h:=raw_cone_det (ε^2) i a b c hab hbc
  have j : jac (rawCone (ε^2) i a) (rawCone (ε^2) i b) (rawCone (ε^2) i c)≠0:=by
    have p:0<(ε^2)^4:=by positivity
    intro k;rw [k] at h;split_ifs at h <;> nlinarith
  have nz (t:E):(if i=t then scale else scale/coneScale ε)≠0 :=by split_ifs <;> first | exact scale_pos.ne' | exact div_ne_zero scale_pos.ne' (cone_pos ε).ne'
  rw [child,child,child,jac_scaled];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _) (nz _)) (nz _)) j

#print axioms tight
#print axioms child_unit
#print axioms child_GR
end
end LQG.Canonical.VarTetra
