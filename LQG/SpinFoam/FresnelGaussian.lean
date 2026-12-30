import LQG.SpinFoam.FresnelQuadratic
import LQG.SpinFoam.FresnelPivotDet

/-! The absolutely convergent coupled complex Gaussian squared is exactly
πⁿ/det A, without choosing the wrong global square-root branch. Fubini
is used only for strictly accretive quadratic forms on real coordinates. -/
namespace LQG.SpinFoam.Fresnel
open Complex Matrix Finset MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}
theorem gaussian_step{δ:ℝ}(d:0<δ)(A:Sq (n+1))(s:symmetric A)(h:coercive δ A):
    gaussian A=(↑Real.pi/A 0 0)^(1/2:ℂ)*gaussian (reduced A):=by
  let e:ℝ×(Fin n→ℝ) ≃ᵐ (Fin (n+1)→ℝ):=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm
  have pe:MeasurePreserving e:=(volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm _
  have expair(t:ℝ)(y:Fin n→ℝ):e (t,y)=Fin.cons t y:=by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,Fin.zero_succAbove]
  have i:=pe.integrable_comp_of_integrable (gauss_integrable d h)
  calc
    gaussian A=∫z:ℝ×(Fin n→ℝ),gauss A (e z):=(pe.integral_comp' (gauss A)).symm
    _=∫y:Fin n→ℝ,∫t:ℝ,gauss A (e (t,y)):=integral_prod_symm _ i
    _=_:=by simp_rw [expair,integrate_pivot d A s h];rw [integral_const_mul];rfl

theorem half_square(z:ℂ):(z^(1/2:ℂ))^2=z:=by rw [one_div];exact cpow_nat_inv_pow z (by decide : (2:ℕ)≠0)
theorem gaussian_det{δ:ℝ}(d:0<δ)(A:Sq n)(s:symmetric A)(h:coercive δ A):
    gaussian A^2*A.det=(↑Real.pi:ℂ)^n:=by
  induction n with
  | zero =>
    have b:gaussian A=1:=by
      have t:=integral_fin_nat_prod_volume_eq_prod (E:=fun _:Fin 0=>ℝ) (fun _ (_:ℝ)=>(1:ℂ))
      simpa only [gaussian,gauss,quad,Finset.univ_eq_empty,Finset.sum_empty,Finset.prod_empty,neg_zero,Complex.exp_zero] using t
    simp [b,Matrix.det_isEmpty]
  | succ k IH =>
    have p:=d.trans_le (pivot_real h 0)
    have ne:A 0 0≠0:=by intro E;rw [E,zero_re] at p;exact lt_irrefl _ p
    have j:=IH (reduced A) (reduced_symm A s) (reduced_coercive d A h)
    rw [gaussian_step d A s h,mul_pow,half_square,pivot_det A ne,pow_succ]
    field_simp [ne];linear_combination (↑Real.pi:ℂ)*j

#print axioms gaussian_step
#print axioms gaussian_det
end
end LQG.SpinFoam.Fresnel
