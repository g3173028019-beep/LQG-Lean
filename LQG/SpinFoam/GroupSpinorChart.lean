import LQG.SpinFoam.BenchmarkAction
import LQG.SpinFoam.ProjectiveHessian
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A six-real-coordinate SL₂(C) chart at either end of a critical
wedge. The two vertices share a *single* CP¹ displacement w. All three
complex coefficients (diagonal/raising/lowering) are independent: the
moving frame is a product of elementary determinant-one matrices. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

structure Jet where
  a:ℂ
  b:ℂ
  c:ℂ

def h (x:Jet)(t:ℝ):ℂ:=Complex.exp (↑t*x.a)
def hi (x:Jet)(t:ℝ):ℂ:=Complex.exp (-(↑t*x.a))
theorem h_hi(x:Jet)(t:ℝ):h x t*hi x t=1:=by rw [h,hi,←exp_add,add_neg_cancel,exp_zero]
theorem hi_h(x:Jet)(t:ℝ):hi x t*h x t=1:=by rw [mul_comm,h_hi]
@[simp] theorem h0(x:Jet):h x 0=1:=by simp [h]
@[simp] theorem hi0(x:Jet):hi x 0=1:=by simp [hi]

/-- D(A) N_+(t b) exp(t a σ₃) N_-(t c); this matrix transports the
spinor, i.e. its conjugate transpose is the physical frame X(t). -/
def raw(A:ℂ)(x:Jet)(t:ℝ):Mat2:=!![
  A*(h x t+(t:ℂ)*x.b*hi x t*((t:ℂ)*x.c)), A*((t:ℂ)*x.b*hi x t);
  A⁻¹*hi x t*((t:ℂ)*x.c), A⁻¹*hi x t]
theorem det_raw{A:ℂ}(A0:A≠0)(x:Jet)(t:ℝ):(raw A x t).det=1:=by
  rw [det_fin_two];simp only [raw,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  field_simp [A0];linear_combination h_hi x t

def frame (A:ℂ)(A0:A≠0)(x:Jet)(t:ℝ):Frame:=⟨(raw A x t)ᴴ,by rw [det_conjTranspose,det_raw A0,star_one]⟩

def along (A:ℂ)(x:Jet)(w:ℂ)(t s:ℝ)(η:ℂ):Spinor:=
  (A*(h x t+(t:ℂ)*x.b*hi x t*((t:ℂ)*(x.c+w)+(s:ℂ)*η)),
   A⁻¹*hi x t*((t:ℂ)*(x.c+w)+(s:ℂ)*η))
def probe (A:ℂ)(x:Jet)(η:ℂ)(t:ℝ):Spinor:=(A*((t:ℂ)*x.b*hi x t)*η,A⁻¹*hi x t*η)

theorem true_transport {A:ℂ}(A0:A≠0)(x:Jet)(w:ℂ)(t s:ℝ)(η:ℂ):
   transport (frame A A0 x t) (1,(t:ℂ)*w+(s:ℂ)*η)=along A x w t s η:=by
  apply Prod.ext <;> simp [transport,frame,raw,conjTranspose_apply,Complex.star_def,along] <;> ring
theorem same_spinor (A:ℂ)(x:Jet)(w:ℂ)(t s:ℝ)(η:ℂ):
    along A x w t s η=spinLine (along A x w t 0 η) (probe A x η t) s:=by
  apply Prod.ext <;> simp [along,spinLine,probe] <;> ring
theorem aligned_axis(A:ℂ)(x:Jet)(w:ℂ)(t:ℝ)(η:ℂ)(h:x.c+w=0):
    along A x w t 0 η=(A*GroupHessian.h x t,0):=by simp [along,h]

/-- Left-trivialized velocities at the chart origin in all three
independent complex sl₂ coordinates, acting on the projective chart. -/
theorem first_coordinate(x:Jet){A:ℂ}(A0:A≠0)(w:ℂ):
   HasDerivAt (fun t:ℝ=>(along A x w t 0 0).1) (A*x.a) 0 ∧
   HasDerivAt (fun t:ℝ=>(along A x w t 0 0).2) (A⁻¹*(x.c+w)) 0:=by
  have T:=Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))
  have H:=((T.mul_const x.a).cexp)
  have I:=((T.mul_const x.a).neg.cexp)
  constructor
  · have Q:=(H.add (((T.mul_const x.b).mul I).mul (T.mul_const (x.c+w)))).const_mul A
    simpa [along,h,hi,Pi.add_apply,Pi.mul_apply,Pi.neg_apply] using Q
  · have Q:=((I.const_mul A⁻¹).fun_mul (T.mul_const (x.c+w)))
    simpa [along,h,hi,Pi.add_apply,Pi.mul_apply,Pi.neg_apply] using Q

#print axioms true_transport
#print axioms first_coordinate
end
end LQG.SpinFoam.GroupHessian
