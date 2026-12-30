import LQG.Canonical.SingleLoopCompactLevel
/-! Reverse graph norm bound: the Lorentzian spin weight controls
both first-order stencil outputs. Together with coercivity this
estimates the actual form norm on the complete character sector,
and controls graph-norm convergence of finite-spin truncations. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
open Finset Filter Topology
theorem imag_all(x:ℕ→ℂ)(n:ℕ):‖imagPart x n‖^2≤
    18*(‖prev (lor x) n‖^2+‖nextc (lor x) n‖^2):=by
  cases n with
  | zero=>
    rw [imag0,norm_mul,norm_mul,Complex.norm_I,one_mul]
    simp only [prev,nextc,norm_zero,zero_pow (by decide : 2≠0),zero_add,lor,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hop_pos _),mul_pow,sq_abs]
    have h:hop 0^2≤18*L 1^2:=by norm_num [hop,spin,L,Real.sq_sqrt]
    exact (by nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖x 1‖)])
  | succ n=>exact imag_bound x n
theorem imag_norm{x:ℕ→ℂ}(h:sqsum (lor x)):mass (imagPart x)≤36*mass (lor x):=by
  have c:=(imag_sq h).tsum_le_tsum (imag_all x) (((prev_sq h).add (next_sq h)).mul_left 18)
  rw [tsum_mul_left,(prev_sq h).tsum_add (next_sq h)] at c
  change mass (imagPart x)≤18*(mass (prev (lor x))+mass (nextc (lor x))) at c
  rw [prev_mass h] at c;linarith [next_mass h]
theorem upper(β:ℝ){x:ℕ→ℂ}(hx:sqsum x)(hl:sqsum (lor x)):
    energy β x≤9/2*mass x+(2*lam β^2+36)*mass (lor x):=by
  have hR:=sq_add (real_sq hx) (sq_left hl (lam β:ℂ))
  have hI:=imag_sq hl
  have point(n:ℕ):‖R β x n‖^2≤2*(‖realPart x n‖^2+lam β^2*‖lor x n‖^2):=by
    simpa only [R,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using norm_plus_sq (realPart x n) ((lam β:ℂ)*lor x n)
  have sumR:=(show sqsum (R β x) from hR).tsum_le_tsum point
    (((real_sq hx).add (hl.mul_left (lam β^2))).mul_left 2)
  rw [tsum_mul_left,(real_sq hx).tsum_add (hl.mul_left (lam β^2)),tsum_mul_left] at sumR
  change mass (R β x)≤2*(mass (realPart x)+lam β^2*mass (lor x)) at sumR
  unfold energy q;rw [(show sqsum (R β x) from hR).tsum_add hI]
  change mass (R β x)+mass (imagPart x)≤_
  linarith [real_norm hx,imag_norm hl]
#print axioms imag_norm
#print axioms upper
end
end LQG.Canonical.SingleLoop.FullForm
