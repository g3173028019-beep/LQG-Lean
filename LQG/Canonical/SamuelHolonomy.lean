import LQG.Canonical.SamuelRotation
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniqueness of the actual SO(3) transport and its trace, for both
hypersurface frames. A common spacetime loop is not enough to fix the real
Barbero holonomy, even with Minkowski ambient geometry. -/
namespace LQG.Canonical.Samuel
open Matrix
noncomputable section

theorem jet_mul {A B : ℝ→Rot} {D E : Rot} {t : ℝ} (hA : MatJet A D t) (hB : MatJet B E t) :
    MatJet (fun s=>A s*B s) (D*B t+A t*E) t := by
  intro i j
  have z:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(hA i k).fun_mul (hB k j))
  simpa only [Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib] using z

theorem skew_cross (w : V3) : (crossMat w).transpose= -(crossMat w) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [crossMat]

/-- Any second differentiable transport obeying the same ODE and initial
condition agrees at all times, not merely at the initial jet. -/
theorem parallel_unique (A B : ℝ→Rot) (S : ℝ→Rot)
    (hA : ∀ t,MatJet A (S t*A t) t) (hB : ∀ t,MatJet B (S t*B t) t)
    (hsk : ∀ t,(S t).transpose= -S t) (ho : ∀ t,(A t).transpose*A t=1)
    (ha : A 0=1) (hb : B 0=1) : B=A := by
  have d (t : ℝ) : MatJet (fun s=>(A s).transpose*B s) 0 t := by
    have tr : MatJet (fun s=>(A s).transpose) (S t*A t).transpose t := fun i j=>hA t j i
    have e := jet_mul tr (hB t)
    simpa only [Matrix.transpose_mul,hsk,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,neg_add_cancel] using e
  funext t
  have h : (A t).transpose*B t=1 := by
    ext i j
    have h':=is_const_of_deriv_eq_zero (fun s=>(d s i j).differentiableAt) (fun s=>(d s i j).deriv) t 0
    simpa [ha,hb] using h'
  have h':=congrArg (fun Q : Rot=>A t*Q) h
  simpa only [←Matrix.mul_assoc,(mul_eq_one_comm.mp (ho t)),Matrix.one_mul,Matrix.mul_one] using h'

def speed (γ k c : ℝ) := Real.sqrt ((γ*k)^2+c^2)
def transporter (γ k c t : ℝ) :=
  rot ((γ*k)/speed γ k c) (c/speed γ k c) (-speed γ k c*t)

theorem boost_norm (γ k c : ℝ) (h : c^2-k^2=1) :
    0<speed γ k c ∧ speed γ k c^2=(γ*k)^2+c^2 ∧
    ((γ*k)/speed γ k c)^2+(c/speed γ k c)^2=1 := by
  have hp : 0<(γ*k)^2+c^2 := by nlinarith [sq_nonneg k,sq_nonneg (γ*k)]
  have n : 0<speed γ k c:=Real.sqrt_pos.mpr hp
  have s : speed γ k c^2=(γ*k)^2+c^2:=Real.sq_sqrt hp.le
  refine ⟨n,s,?_⟩
  field_simp; nlinarith

theorem generator_scale (γ k c : ℝ) (h : c^2-k^2=1) :
    (-speed γ k c) • crossMat ![0,(γ*k)/speed γ k c,c/speed γ k c] =
      -crossMat ![0,γ*k,c] := by
  have hn:=(boost_norm γ k c h).1.ne'
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [crossMat] <;> field_simp

theorem physical_ode (γ k c t : ℝ) (h : c^2-k^2=1) :
    MatJet (transporter γ k c) (-(crossMat (barbero γ k c t))*transporter γ k c t) t := by
  have z:=rot_ode ((γ*k)/speed γ k c) (c/speed γ k c) (-speed γ k c) t (boost_norm γ k c h).2.2
  rw [generator_scale γ k c h] at z; rw [connection_on_circle]; exact z

theorem initial_frame (γ k c : ℝ) (h : c^2-k^2=1) : transporter γ k c 0=1 := by
  simp [transporter,rot_zero _ _ (boost_norm γ k c h).2.2]

theorem physical_SO (γ k c t : ℝ) (h : c^2-k^2=1) :
    (transporter γ k c t).transpose*transporter γ k c t=1 ∧ (transporter γ k c t).det=1 :=
  rot_SO _ _ _ (boost_norm γ k c h).2.2

theorem physical_unique (γ k c : ℝ) (h : c^2-k^2=1) (B : ℝ→Rot)
    (hB : ∀ t,MatJet B (-(crossMat (barbero γ k c t))*B t) t) (hb : B 0=1) :
    B=transporter γ k c := by
  apply parallel_unique _ B (fun t=>-crossMat (barbero γ k c t)) (fun t=>physical_ode γ k c t h) hB
  · intro t; simp [Matrix.transpose_neg,skew_cross]
  · exact fun t=>(physical_SO γ k c t h).1
  · exact initial_frame γ k c h
  · exact hb

theorem traced (γ k c t : ℝ) (h : c^2-k^2=1) :
    (transporter γ k c t).trace=1+2*Real.cos (speed γ k c*t) := by
  rw [transporter,spin_one_trace _ _ _ (boost_norm γ k c h).2.2]
  simp

#print axioms physical_unique
#print axioms traced
end
end LQG.Canonical.Samuel
