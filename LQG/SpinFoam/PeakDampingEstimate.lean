import LQG.SpinFoam.MultiplicativeWeightedIBP
import Mathlib.Data.Nat.Choose.Sum

/-! Retaining k powers of the angular attenuation at the endpoints of
the integration-by-parts recursion gives an honest m^{-k} bound, even
arbitrarily close to the real saturated set (where a uniform
exponential bound is false). -/
namespace LQG.SpinFoam.KernelIBP
open Finset MeasureTheory
noncomputable section
theorem peak_damping {r:ℝ}(r0:0≤r)(r1:r≤1)(m k:ℕ):
    ((m+1:ℕ):ℝ)^k*r^m*(1-r^2)^k≤2^k*k.factorial:=by
  have nn:0≤1-r:=by linarith
  have eq:=add_pow (1-r) r (m+k)
  have term:(1-r)^k*r^((m+k)-k)*((m+k).choose k:ℝ)≤∑i∈range (m+k+1),(1-r)^i*r^((m+k)-i)*((m+k).choose i:ℝ):=by
    apply single_le_sum (f:=fun i=>(1-r)^i*r^((m+k)-i)*((m+k).choose i:ℝ)) (fun i _=>by positivity);simp
  rw [←eq,sub_add_cancel,one_pow,Nat.add_sub_cancel] at term
  have nat:=Nat.pow_succ_le_ascFactorial (m+1) k
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at nat
  have natR:((m+1:ℕ):ℝ)^k≤(k.factorial:ℝ)*((m+k).choose k:ℝ):=by exact_mod_cast nat
  have a:0≤1-r^2:=by nlinarith [mul_nonneg nn (show 0≤1+r by linarith)]
  have b:1-r^2≤2*(1-r):=by nlinarith [sq_nonneg (1-r)]
  calc
    _ ≤ ((k.factorial:ℝ)*((m+k).choose k:ℝ))*r^m*(2*(1-r))^k:=by gcongr
    _ = (2^k*(k.factorial:ℝ))*((1-r)^k*r^m*((m+k).choose k:ℝ)):=by rw [mul_pow];ring
    _ ≤ _:=by simpa using mul_le_mul_of_nonneg_left term (by positivity :0≤2^k*(k.factorial:ℝ))
/-- The general recurrence drops exactly one order in m each time and
retains a controlled damping remainder. Integrated masses need not be
finite-volume domain constants. -/
theorem finite_damped_recursion(N m:ℕ)(I D:ℕ→ℂ)(b:ℝ)(bn:0≤b)
    (rec:∀j<N,((m+1:ℕ):ℂ)*(I j-D j) = -I (j+1))
    (damp:∀j<N,((m+1:ℕ):ℝ)^N*‖D j‖≤b)(top:‖I N‖≤b):
    ((m+1:ℕ):ℝ)^N*‖I 0‖≤(N+1:ℕ)*b:=by
  let h:ℝ:=m+1;have big:1≤h:=by dsimp [h];linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hp:0<h:=lt_of_lt_of_le zero_lt_one big
  have sy(j:ℕ)(hj:j<N):h*‖I j-D j‖=‖I (j+1)‖:=by
    have ex : ((m+1:ℕ):ℝ) * ‖I j-D j‖=‖I (j+1)‖ := by
      simpa only [norm_mul,norm_natCast,norm_neg] using congrArg norm (rec j hj)
    simpa only [h,Nat.cast_add,Nat.cast_one] using ex

  have H(p:ℕ):∀j,j+p=N→h^p*‖I j‖≤(p+1:ℕ)*b:=by
    induction p with
    | zero=>intro j je;simp at je;simpa [je] using top
    | succ p ih=>
      intro j je
      have jn:j<N:=by omega
      have prev:=ih (j+1) (by omega)
      have d:h^(p+1)*‖D j‖≤b:=(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big (by omega :p+1≤N)) (norm_nonneg _)).trans (by simpa [h] using damp j jn)
      have triangle:=norm_add_le (D j) (I j-D j)
      rw [add_sub_cancel] at triangle
      calc
        _ ≤ h^(p+1)*(‖D j‖+‖I j-D j‖):=mul_le_mul_of_nonneg_left triangle (pow_nonneg hp.le _)
        _ = h^(p+1)*‖D j‖ + h^p*‖I (j+1)‖:=by rw [mul_add,←sy j jn,pow_succ];ring
        _ ≤ _:=by push_cast at prev ⊢;linarith
  simpa [h] using H N 0 (by omega)
#print axioms peak_damping
#print axioms finite_damped_recursion
end
end LQG.SpinFoam.KernelIBP
