import LQG.Canonical.SamuelFrame
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Rodrigues transport in a fixed rotating orthonormal frame, in the actual
spin-one (SO(3)) representation; using only an algebra-valued Wilson
projection would not distinguish all the holonomies under consideration. -/
namespace LQG.Canonical.Samuel
open Matrix
noncomputable section
abbrev Rot := Matrix (Fin 3) (Fin 3) ℝ
def axes (u v : ℝ) : Rot := Matrix.of ![![1,0,0],![0,v,u],![0,-u,v]]
def rz (t : ℝ) : Rot := Matrix.of ![![Real.cos t,-Real.sin t,0],![Real.sin t,Real.cos t,0],![0,0,1]]
def jz : Rot := Matrix.of ![![0,-1,0],![1,0,0],![0,0,0]]
def crossMat (w : V3) : Rot := Matrix.of ![![0,-w 2,w 1],![w 2,0,-w 0],![-w 1,w 0,0]]
def rot (u v t : ℝ) := axes u v * rz t * (axes u v).transpose

theorem axes_ortho (u v : ℝ) (hn : u^2+v^2=1) :
    (axes u v).transpose*axes u v=1 ∧ axes u v*(axes u v).transpose=1 ∧ (axes u v).det=1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,axes,Matrix.of_apply,Matrix.transpose_apply,Fin.sum_univ_three,Matrix.one_apply] <;> nlinarith
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,axes,Matrix.of_apply,Matrix.transpose_apply,Fin.sum_univ_three,Matrix.one_apply] <;> nlinarith
  · norm_num [Matrix.det_fin_three,axes,Matrix.of_apply]; nlinarith

theorem rz_ortho (t : ℝ) : (rz t).transpose*rz t=1 ∧ (rz t).det=1 := by
  have h:= Real.sin_sq_add_cos_sq t
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,rz,Matrix.of_apply,Matrix.transpose_apply,Fin.sum_univ_three,Matrix.one_apply] <;> nlinarith
  · norm_num [Matrix.det_fin_three,rz,Matrix.of_apply]; nlinarith

theorem rot_SO (u v t : ℝ) (hn : u^2+v^2=1) :
    (rot u v t).transpose*rot u v t=1 ∧ (rot u v t).det=1 := by
  obtain ⟨h₁,h₂,h₃⟩:=axes_ortho u v hn
  obtain ⟨h₄,h₅⟩:=rz_ortho t
  constructor
  · unfold rot
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _=axes u v*((rz t).transpose*((axes u v).transpose*axes u v)*rz t)*(axes u v).transpose := by simp [Matrix.mul_assoc]
      _=_ := by rw [h₁,Matrix.mul_one,h₄,Matrix.mul_one,h₂]
  · simp [rot,Matrix.det_mul,h₃,h₅]

theorem rot_zero (u v : ℝ) (hn : u^2+v^2=1) : rot u v 0=1 := by
  have z : rz 0=1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [rz,Matrix.one_apply]
  simpa [rot,z] using (axes_ortho u v hn).2.1

theorem conjugate_cross (u v : ℝ) : axes u v*jz*(axes u v).transpose=crossMat ![0,u,v] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three,axes,jz,crossMat,Matrix.of_apply,Matrix.transpose_apply]

theorem spin_one_trace (u v t : ℝ) (hn : u^2+v^2=1) : (rot u v t).trace=1+2*Real.cos t := by
  unfold rot
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,(axes_ortho u v hn).1,Matrix.one_mul]
  simp [rz,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,Fin.sum_univ_three]; ring

def MatJet (A : ℝ→Rot) (B : Rot) (t : ℝ) := ∀ i j,HasDerivAt (fun s=>A s i j) (B i j) t

theorem rjet (ω t : ℝ) : MatJet (fun s=>rz (ω*s)) (ω • (jz*rz (ω*t))) t := by
  have d:= (hasDerivAt_id t).const_mul ω
  have cs:= (Real.hasDerivAt_cos (ω*t)).comp t d
  have sn:= (Real.hasDerivAt_sin (ω*t)).comp t d
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Matrix.smul_apply,rz,jz,Matrix.of_apply,Fin.sum_univ_three] <;>
    first | simpa [Function.comp_def,mul_comm] using cs | simpa [Function.comp_def,mul_comm] using sn.fun_neg
          | simpa [Function.comp_def,mul_comm] using sn | apply hasDerivAt_const

theorem jet_const_mul {A : ℝ→Rot} {B : Rot} {t : ℝ} (M : Rot) (h : MatJet A B t) :
    MatJet (fun s=>M*A s) (M*B) t := by
  intro i j; exact HasDerivAt.fun_sum (u:=Finset.univ) fun k _=>(h k j).const_mul (M i k)

theorem jet_mul_const {A : ℝ→Rot} {B : Rot} {t : ℝ} (h : MatJet A B t) (M : Rot) :
    MatJet (fun s=>A s * M) (B*M) t := by
  intro i j; exact HasDerivAt.fun_sum (u:=Finset.univ) fun k _=>(h i k).mul_const (M k j)

theorem rot_ode (u v ω t : ℝ) (hn : u^2+v^2=1) :
    MatJet (fun s=>rot u v (ω*s)) ((ω • crossMat ![0,u,v])*rot u v (ω*t)) t := by
  have h:=jet_mul_const (jet_const_mul (axes u v) (rjet ω t)) (axes u v).transpose
  have eq : axes u v*(ω • (jz*rz (ω*t)))*(axes u v).transpose=
      (ω • crossMat ![0,u,v])*rot u v (ω*t) := by
    rw [←conjugate_cross]
    simp only [rot,Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    calc
      _=(axes u v*jz)*((1:Rot)*rz (ω*t))*(axes u v).transpose := by simp [Matrix.mul_assoc]
      _=_ := by rw [←(axes_ortho u v hn).1]; simp [Matrix.mul_assoc]
  rw [←eq]; exact h

#print axioms rot_SO
#print axioms rot_ode
#print axioms spin_one_trace
end
end LQG.Canonical.Samuel
