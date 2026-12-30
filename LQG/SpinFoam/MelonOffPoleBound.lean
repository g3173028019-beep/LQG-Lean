import LQG.SpinFoam.MelonFaceResolvent
/-! On the closed unit disk, radial approach cannot create a pole away
from the point z=1. Uniform in the radial regulator q∈[0,1]; the
sharp Eulerian numerator value at that point is 120. -/
namespace LQG.SpinFoam.Melon
open Complex
noncomputable section
lemma numerator_bound {z:ℂ}(hz:‖z‖≤1):‖numerator z‖≤120:=by
  have k (j:ℕ):‖z^j‖≤1:=by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hz
  have v (a j:ℕ):‖(a:ℂ)*z^j‖≤(a:ℝ):=by rw [norm_mul,Complex.norm_natCast];exact mul_le_of_le_one_right (Nat.cast_nonneg _) (k j)
  have v1:=v 26 1;rw [pow_one] at v1
  unfold numerator
  calc _ ≤ ‖(1:ℂ)‖+‖26*z‖+‖66*z^2‖+‖26*z^3‖+‖z^4‖:=by
         apply (norm_add_le ..).trans;gcongr
         apply (norm_add_le ..).trans;gcongr
         apply (norm_add_le ..).trans;gcongr
         exact norm_add_le ..
       _≤120:=by simp only [norm_mul,norm_pow,norm_one];norm_num; nlinarith only [hz,pow_le_one₀ (norm_nonneg z) hz (n:=2),pow_le_one₀ (norm_nonneg z) hz (n:=3),pow_le_one₀ (norm_nonneg z) hz (n:=4)]
lemma radial_denominator(q:ℝ)(q0:0≤q)(q1:q≤1){z:ℂ}(z1:‖z‖≤1):
    ‖1-z‖≤2*‖1-(q:ℂ)*z‖:=by
  have N:‖(q:ℂ)*z‖≤q:=by rw [norm_mul,norm_real,Real.norm_of_nonneg q0];exact mul_le_of_le_one_right q0 z1
  have T:=norm_sub_norm_le (1:ℂ) ((q:ℂ)*z);rw [norm_one] at T
  have E:‖(q:ℂ)*z-z‖≤1-q:=by
    rw [show (q:ℂ)*z-z=((q:ℂ)-1)*z by ring,←ofReal_one,←ofReal_sub,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    simpa only [neg_sub] using mul_le_of_le_one_right (sub_nonneg.mpr q1) z1
  have H:=norm_add_le (1-(q:ℂ)*z) ((q:ℂ)*z-z);rw [sub_add_sub_cancel] at H
  linarith
lemma resolvent_bound(q s:ℝ)(q0:0≤q)(q1:q≤1)(s0:0<s){z:ℂ}(z1:‖z‖≤1)(away:s≤‖1-z‖):
    ‖resolvent ((q:ℂ)*z)‖≤120/(s/2)^6:=by
  have k:‖(q:ℂ)*z‖≤1:=by rw [norm_mul,norm_real,Real.norm_of_nonneg q0];exact mul_le_one₀ q1 (norm_nonneg _) z1
  have den:s/2≤‖1-(q:ℂ)*z‖:=by linarith [radial_denominator q q0 q1 z1]
  rw [resolvent,norm_div,norm_pow];exact div_le_div₀ (by norm_num) (numerator_bound k) (by positivity) (pow_le_pow_left₀ (by positivity) den 6)
#print axioms resolvent_bound
end
end LQG.SpinFoam.Melon
