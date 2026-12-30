import LQG.Kinematics.WilsonGaussOrbitClassification
import LQG.Kinematics.SpinAxis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Tactic
/-! Adapter to the project's actual complex matrix SU(2). The equality
of a unitary inverse and the determinant-one adjugate recovers the
usual quaternion shape for EVERY group element. Normalization in the
generic orbit theorem is supplied by the ordinary real square root. -/
noncomputable section
namespace LQG.Kinematics.Graph.WilsonMatrix
open LQG.Kinematics.PetalOrientation
open SpinAxis Matrix
abbrev CM:=Matrix (Fin 2) (Fin 2) ℂ

instance : Euclidean ℝ where
  nontrivial:=one_ne_zero
  normalize n hn:=by
    have nonneg:0≤n.dot n := by dsimp [V.dot];nlinarith [sq_nonneg n.x,sq_nonneg n.y,sq_nonneg n.z]
    have pos:0<n.dot n := by
      apply lt_of_le_of_ne nonneg
      intro h
      apply hn
      dsimp [V.dot] at h
      apply V.ext <;> dsimp [V.zero] <;> nlinarith [sq_nonneg n.x,sq_nonneg n.y,sq_nonneg n.z]
    have t:Real.sqrt (n.dot n)≠0:=ne_of_gt (Real.sqrt_pos.2 pos)
    refine ⟨(Real.sqrt (n.dot n))⁻¹,?_⟩
    field_simp [t]
    nlinarith [Real.sq_sqrt nonneg]

def codeM (m:CM):Q ℝ:=⟨(m 0 0).re,⟨(m 0 0).im,(m 0 1).re,(m 0 1).im⟩⟩
def repr (q:Q ℝ):CM:=pairMat ⟨q.s,q.v.x⟩ ⟨q.v.y,q.v.z⟩
theorem code_repr (q:Q ℝ):codeM (repr q)=q:=rfl
theorem faithful {p q:Q ℝ} (h:repr p=repr q):p=q:=by simpa only [code_repr] using congrArg codeM h
theorem multiplication (p q:Q ℝ):repr (p.prod q)=repr p*repr q:=by
  ext i j;fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [repr,pairMat,Q.prod,V.dot,V.cross,V.plus,V.scale,Matrix.mul_apply,
      Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.star_def] <;> ring
theorem conjugation (p:Q ℝ):repr p.bar=star (repr p):=by
  ext i j;fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [repr,pairMat,Q.bar,V.neg,Matrix.star_eq_conjTranspose,Complex.star_def]
theorem trace_formula (q:Q ℝ):(repr q).trace=(q.tr:ℂ):=by
  apply Complex.ext <;>
    simp [repr,pairMat,Matrix.trace,Fin.sum_univ_two,Q.tr,Complex.star_def] <;> ring
theorem special (q:Q ℝ) (hq:q.norm=1):repr q∈Matrix.specialUnitaryGroup (Fin 2) ℂ:=by
  apply SpinAxis.pair_mem
  simpa [Complex.normSq_apply,Q.norm,V.dot,add_assoc] using hq

def code (g:SU2):Q ℝ:=codeM g.val
theorem unitary_shape (g:SU2):repr (code g)=g.val:=by
  have det:g.val.det=1:=(Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  have left:star g.val*g.val=1:=Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have right:g.val*g.val.adjugate=1:=by rw [Matrix.mul_adjugate,det,one_smul]
  have inv:star g.val=g.val.adjugate:=by
    calc star g.val=star g.val*1:=(mul_one _).symm
         _=star g.val*(g.val*g.val.adjugate):=by rw [right]
         _=g.val.adjugate:=by rw [←mul_assoc,left,one_mul]
  rw [Matrix.adjugate_fin_two] at inv
  have d:=congrFun (congrFun inv 0) 0
  have c:=congrFun (congrFun inv 1) 0
  change star (g.val 0 0)=g.val 1 1 at d
  change star (g.val 0 1)= -g.val 1 0 at c
  ext i j;fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · change -star (g.val 0 1)=g.val 1 0;rw [c,neg_neg]
  · exact d

theorem code_mul (g h:SU2):code (g*h)=(code g).prod (code h):=by
  apply faithful;rw [unitary_shape,multiplication,unitary_shape,unitary_shape];rfl
theorem code_inv (g:SU2):code g⁻¹=(code g).bar:=by
  apply faithful;rw [unitary_shape,conjugation,unitary_shape];rfl
theorem matrixTrace (g:SU2):g.val.trace=((code g).tr:ℂ):=by
  rw [←trace_formula,unitary_shape]
def fromUnit (q:Q ℝ) (h:q.norm=1):SU2:=⟨repr q,special q h⟩
theorem fromUnit_code (q:Q ℝ) (h:q.norm=1):code (fromUnit q h)=q:=code_repr q
#print axioms unitary_shape
#print axioms code_mul
#print axioms matrixTrace
end LQG.Kinematics.Graph.WilsonMatrix
