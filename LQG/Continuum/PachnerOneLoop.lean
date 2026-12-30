import LQG.Continuum.PachnerIndependentHessian
import LQG.Continuum.PachnerFlatTangents
import LQG.Continuum.PachnerFresnel
/-! The full fourteen-dimensional Schur correction vanishes independently
of the formula (49) for the Hessian. Input: on every flat embedding the
fine-minus-coarse Regge first variations coincide, hence its Hessian kills
coordinate displacements (the ordinary differentiated flat-move identity).
The pivot itself is supplied by the *direct normal-plane derivation*. -/
noncomputable section
open Finset Filter Complex Real
open scoped Topology
namespace LQG.Continuum.Pachner42
abbrev Hess:=Matrix (Fin 15) (Fin 15) ℝ
def flatKernel (p:Data6)(H:Hess):Prop:=∀i v c, (∑e:Fin 15,H i e*(J p e v c:ℝ))=0
theorem boundary_response (p:Data6)(H:Hess)(T:flatKernel p H)
 (v:Fin 14→Fin 6)(c:Fin 14→Fin 4)(L:Matrix (Fin 14) (Fin 14) ℤ)
 (cert:∀b e,response p v c L b e=spec b e)(i:Fin 15)(b:Fin 14):
    H i b.succ= -(jump b:ℝ)/64*H i 0:=by
  have t:(∑e:Fin 15,H i e*(response p v c L b e:ℝ))=0:=by
    simp only [response,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
    rw [Finset.sum_comm];apply Finset.sum_eq_zero;intro j _
    calc
      _=(∑e:Fin 15,H i e*(J p e (v j) (c j):ℝ))*(L b j:ℝ):=by
        rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro e _;ring
      _=0:=by rw [T i (v j) (c j),zero_mul]
  simp_rw [cert] at t;rw [Fin.sum_univ_succ] at t
  simp [spec,Finset.mul_ite] at t
  linarith
def schur (H:Hess)(i j:Fin 14):ℝ:=H i.succ j.succ-H i.succ 0*(H 0 0)⁻¹*H 0 j.succ
theorem all_schur (p:Data6)(H:Hess)(T:flatKernel p H)(h:H 0 0≠0)
 (v:Fin 14→Fin 6)(c:Fin 14→Fin 4)(L:Matrix (Fin 14) (Fin 14) ℤ)
 (cert:∀b e,response p v c L b e=spec b e)(i j:Fin 14):schur H i j=0:=by
  have a:=boundary_response p H T v c L cert
  unfold schur;rw [a i.succ j,a 0 j];field_simp;ring
theorem move_A (H:Hess)(T:flatKernel A H)(h:H 0 0=deriv (bulkGradient 11 32 32) (-4)):
    (∀i j,schur H i j=0) ∧ Tendsto (regulated (H 0 0) true) (𝓝[>] (0:ℝ))
    (𝓝 (↑(sqrt (2*Real.pi/(H 0 0)))*Complex.exp ((Real.pi:ℂ)/4*I))):=by
  rw [direct_A.deriv] at h
  exact ⟨all_schur A H T (by rw [h];norm_num) vA cA liftA all_flat_A,
     abel_phase (H 0 0) (by rw [h];norm_num) true⟩
theorem move_B (H:Hess)(T:flatKernel B H)(h:H 0 0=deriv (bulkGradient (-1) 8 (-12)) 4):
    (∀i j,schur H i j=0) ∧ Tendsto (regulated (-(H 0 0)) false) (𝓝[>] (0:ℝ))
    (𝓝 (↑(sqrt (2*Real.pi/(-(H 0 0))))*Complex.exp ((Real.pi:ℂ)/4*(-I)))):=by
  rw [direct_B.deriv] at h
  exact ⟨all_schur B H T (by rw [h];norm_num) vB cB liftB all_flat_B,
     abel_phase (-(H 0 0)) (by rw [h];norm_num) false⟩
#print axioms move_A
#print axioms move_B
end LQG.Continuum.Pachner42
