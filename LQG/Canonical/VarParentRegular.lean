import LQG.Canonical.VarParentGraph

/-! Every corner and the marked vertex itself satisfy the paper's
general-position (GR) condition. All ten edges are straight analytic
segments; every three *incident* tangents at each endpoint span space. -/
namespace LQG.Canonical.VarTetra.Parent
open Matrix LQG.Geometry.FluxTetrahedron
noncomputable section
def zPoint:P→Fin 3→ℤ:=![![0,0,0],![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]
def realPoint (i:P):V:=scale • fun a=>(zPoint i a:ℝ)
theorem geometric_points:realPoint 0=0 ∧ ∀i:E,realPoint i.succ=edge i:=by
  constructor
  · ext a;fin_cases a <;> simp [realPoint,zPoint]
  · intro i;funext a;fin_cases i <;> fin_cases a <;> simp [realPoint,zPoint,edge,rawDir]
def detZ (u v w:Fin 3→ℤ):ℤ:=
  u 0*(v 1*w 2-v 2*w 1)+u 1*(v 2*w 0-v 0*w 2)+u 2*(v 0*w 1-v 1*w 0)
theorem oriented_nonzero :∀v i j k:P, i≠v→j≠v→k≠v→i≠j→i≠k→j≠k→
    detZ (zPoint i-zPoint v) (zPoint j-zPoint v) (zPoint k-zPoint v)≠0:=by decide
def castVec (u:Fin 3→ℤ):V:=fun a=>(u a:ℝ)
theorem det_cast (a b c:Fin 3→ℤ):
    jac (castVec a) (castVec b) (castVec c)=(detZ a b c:ℝ):=by
  simp [jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail,castVec,detZ];ring
theorem segment_vec (v i:P):realPoint i-realPoint v=scale •castVec (zPoint i-zPoint v):=by
  ext a;simp [realPoint,castVec];ring
theorem all_vertices_GR (v i j k:P) (hi:i≠v) (hj:j≠v) (hk:k≠v) (h₁:i≠j) (h₂:i≠k) (h₃:j≠k):
    jac (realPoint i-realPoint v) (realPoint j-realPoint v) (realPoint k-realPoint v)≠0:=by
  simp only [segment_vec,jac_scaled,det_cast]
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero scale_pos.ne' scale_pos.ne') scale_pos.ne')
  exact_mod_cast oriented_nonzero v i j k hi hj hk h₁ h₂ h₃
#print axioms geometric_points
#print axioms all_vertices_GR
end
end LQG.Canonical.VarTetra.Parent
