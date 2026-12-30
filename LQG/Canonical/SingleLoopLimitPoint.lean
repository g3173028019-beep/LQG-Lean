import LQG.Canonical.SingleLoopJacobi
/-! No boundary condition at infinite spin is available in the
one-loop Hamiltonian's Jacobi domain. Prove the boundary Wronskian
vanishes whenever it has a limit, directly from the physical linear
hopping coefficients, square summability and harmonic divergence. -/
namespace LQG.Canonical.SingleLoop
noncomputable section
open Finset Filter Topology
def sqsum(x:ℕ→ℂ):Prop:=Summable (fun n=>‖x n‖^2)
def envelope(x y:ℕ→ℂ)(n:ℕ):ℝ:=
  ‖x n‖^2+‖x (n+1)‖^2+‖y n‖^2+‖y (n+1)‖^2
theorem summable_envelope {x y:ℕ→ℂ} (hx:sqsum x) (hy:sqsum y):
    Summable (envelope x y):=by
  have x1:Summable (fun n:ℕ=>‖x (n+1)‖^2):=(summable_nat_add_iff 1).mpr hx
  have y1:Summable (fun n:ℕ=>‖y (n+1)‖^2):=(summable_nat_add_iff 1).mpr hy
  exact ((hx.add x1).add hy).add y1
theorem boundary_bound (x y:ℕ→ℂ)(n:ℕ):
    ‖flux hop x y n‖≤hop n*envelope x y n:=by
  have e1:‖star (x n)*y (n+1)-star (x (n+1))*y n‖≤‖x n‖*‖y (n+1)‖+‖x (n+1)‖*‖y n‖:=by
    simpa only [norm_mul,norm_star] using norm_sub_le (star (x n)*y (n+1)) (star (x (n+1))*y n)
  rw [flux,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hop_pos n)]
  apply mul_le_mul_of_nonneg_left _ (hop_pos n).le
  apply e1.trans;unfold envelope
  nlinarith only [sq_nonneg (‖x n‖-‖y (n+1)‖), sq_nonneg (‖x (n+1)‖-‖y n‖),
    sq_nonneg ‖x n‖,sq_nonneg ‖x (n+1)‖,sq_nonneg ‖y n‖,sq_nonneg ‖y (n+1)‖]
theorem frequently_small {x y:ℕ→ℂ} (hx:sqsum x)(hy:sqsum y) {ε:ℝ} (hε:0<ε):
    ∃ᶠ n in atTop,‖flux hop x y n‖<ε:=by
  by_contra! h
  have bound:∀ᶠ n in atTop,‖1/hop n‖≤(1/ε)*envelope x y n:=by
    filter_upwards [h] with n hn
    have hn':ε≤hop n*envelope x y n:=hn.trans (boundary_bound x y n)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [hop_pos n])]
    rw [one_div_mul_eq_div]
    exact (div_le_div_iff₀ (hop_pos n) hε).mpr (by nlinarith only [hn'])
  exact no_summable_inverse (Summable.of_norm_bounded_eventually_nat ((summable_envelope hx hy).mul_left (1/ε)) bound)
theorem flux_limit_zero {x y:ℕ→ℂ} (hx:sqsum x)(hy:sqsum y) {z:ℂ}
    (limit:Tendsto (flux hop x y) atTop (𝓝 z)):z=0:=by
  by_contra nz
  have hz:0<‖z‖:=norm_pos_iff.mpr nz
  have high:∀ᶠ n in atTop,‖z‖/2<‖flux hop x y n‖:=
    limit.norm.eventually_const_lt (by linarith)
  have low:=frequently_small hx hy (show 0<‖z‖/2 by linarith)
  obtain ⟨k,lo,hi⟩:=(low.and_eventually high).exists
  exact lo.not_gt hi
#print axioms boundary_bound
#print axioms frequently_small
#print axioms flux_limit_zero
end
end LQG.Canonical.SingleLoop
