import LQG.Phenomenology.QuantumDensityHopping

/-! # Uniform error in the translated, constant-hopping model
For any Hilbert packet bounded pointwise by one, the squared deviation
of the true operator from the half-line Dirichlet Toeplitz action is
summable and uniformly bounded, independent of the support length.
-/
namespace LQG.Phenomenology.QuantumDensity
open Real Finset Filter
open scoped BigOperators Topology
noncomputable section

def flat (f:Tape):Tape
  | 0=>(1/2:ℂ)*f 0-(1/4:ℂ)*f 1
  | j+1=>(1/2:ℂ)*f (j+1)-(1/4:ℂ)*f j-(1/4:ℂ)*f (j+2)
def errEnvelope : ℕ→ℝ
  | 0=>2*defect 0^2
  | j+1=>2*(defect j^2+defect (j+1)^2)

theorem envelope_partial (N:ℕ):
    ∑j∈range (N+1),errEnvelope j=4*(∑j∈range (N+1),defect j^2)-2*defect N^2:=by
  induction N with
  | zero=>simp [errEnvelope];ring
  | succ n ih=>rw [sum_range_succ,ih,sum_range_succ (n:=n+1)];rw [errEnvelope];ring

theorem envelope_budget (N:ℕ):∑j∈range N,errEnvelope j≤1:=by
  cases N with
  | zero=>simp
  | succ n=>
    rw [envelope_partial]
    have h:=defect_sum_le (n+1)
    have hh:0≤tailBudget (n+1):=by unfold tailBudget;positivity
    nlinarith [sq_nonneg (defect n)]

theorem sum_norm_sq (u v:ℂ):‖u+v‖^2≤2*(‖u‖^2+‖v‖^2):=by
  have hh:=norm_add_le u v
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤‖u‖+‖v‖+‖u+v‖ by positivity),sq_nonneg (‖u‖-‖v‖)]

theorem defect_action (f:Hilb) (hf:∀n,‖f n‖≤1) (n:ℕ):
    ‖dimensionlessDensity f n - flat f n‖^2≤errEnvelope n:=by
  have h (j m:ℕ):‖-(defect j:ℂ)*f m‖^2≤defect j^2:=by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (defect_bounds _).1,mul_pow]
    have hpow:‖f m‖^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr (hf m)) (show 0≤1+‖f m‖ by positivity)]
    exact (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)).trans_eq (mul_one _)
  cases n with
  | zero=>
    have he:dimensionlessDensity f 0-flat f 0=-(defect 0:ℂ)*f 1:=by
      rw [boundary_row,flat,defect];push_cast;ring
    rw [he,errEnvelope];linarith [sq_nonneg (defect 0),h 0 1]
  | succ n=>
    have he:dimensionlessDensity f (n+1)-flat f (n+1)= -(defect n:ℂ)*f n+ -(defect (n+1):ℂ)*f (n+2):=by
      rw [interior_row,flat];simp only [defect,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,
        Complex.ofReal_ofNat];ring
    rw [he,errEnvelope]
    exact (sum_norm_sq ..).trans (by linarith [h n n,h (n+1) (n+2)])

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.defect_action
