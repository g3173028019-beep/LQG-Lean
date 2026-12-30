import LQG.Canonical.SingleLoopCoercive
/-! An explicit Immirzi-independent lower bound, avoiding compactness.
Four lowest spin coefficients are controlled by the actual exceptional
endpoint and imaginary recurrence; the complement is bounded by the
full Lorentzian tail. Constants are rigorous, not optimized eigenvalues. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
open Finset
def scale(β:ℝ)(x:ℕ→ℂ):ℝ:=Real.sqrt (energy β x)
theorem scale_sq(β:ℝ)(x:ℕ→ℂ):scale β x^2=energy β x:=
  Real.sq_sqrt (tsum_nonneg (fun i=>show 0≤q β x i by unfold q;positivity))
theorem rows_le(β:ℝ){x:ℕ→ℂ}(h:Summable (q β x))(i:ℕ):
    ‖R β x i‖≤ scale β x ∧ ‖imagPart x i‖≤ scale β x:=by
  have k:q β x i≤energy β x:=h.le_tsum i (fun n _=>show 0≤q β x n by unfold q;positivity)
  unfold q at k;have p:=scale_sq β x;have d:0≤ scale β x:=Real.sqrt_nonneg _
  constructor <;>apply (sq_le_sq₀ (norm_nonneg _) d).mp <;>nlinarith only [k,p,sq_nonneg ‖R β x i‖,sq_nonneg ‖imagPart x i‖]
theorem endpoint(β:ℝ){x:ℕ→ℂ}(h:Summable (q β x)):
    ‖x 0‖≤2*scale β x ∧ ‖x 1‖≤(4/5)*scale β x:=by
  obtain ⟨re,im⟩:=rows_le β h 0
  rw [imag0,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hop_pos _)] at im
  norm_num [hop,spin] at im
  have second:‖x 1‖≤(4/5)*scale β x:=by linarith
  have a:R β x 0-(3/4:ℂ)*x 1=(lam β:ℂ)*(L 0:ℂ)*x 0:=by rw [R,real0,lor];ring
  have ne:=norm_sub_le (R β x 0) ((3/4:ℂ)*x 1)
  rw [a,norm_mul,norm_mul,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤lam β by unfold lam;positivity),abs_of_nonneg (show 0≤L 0 from Real.sqrt_nonneg _)] at ne
  norm_num at ne
  have hL:(4/5:ℝ)≤ L 0:=by norm_num [L,spin];nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  have hl:1≤lam β:=by unfold lam;nlinarith [sq_nonneg β]
  have c:4/5≤lam β*L 0:=by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤L 0 from Real.sqrt_nonneg _)]
  constructor
  · nlinarith only [re,ne,second,mul_le_mul_of_nonneg_right c (norm_nonneg (x 0))]
  · exact second
theorem next_bound(β:ℝ){x:ℕ→ℂ}(h:Summable (q β x))(n:ℕ):‖x (n+2)‖≤‖x n‖+scale β x:=by
  have a:(hop n:ℂ)*x n-Complex.I*imagPart x (n+1)=(hop (n+1):ℂ)*x (n+2):=by
    rw [imag_succ];ring_nf;simp [Complex.I_sq] <;>ring
  have ne:=norm_sub_le ((hop n:ℂ)*x n) (Complex.I*imagPart x (n+1))
  rw [a,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (hop_pos _),abs_of_pos (hop_pos _)] at ne
  have m:hop n≤hop (n+1):=by unfold hop spin;push_cast;linarith
  have l:1≤hop (n+1):=by unfold hop spin;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply (mul_le_mul_iff_right₀ (hop_pos (n+1))).mp
  nlinarith only [ne,(rows_le β h (n+1)).2,mul_le_mul_of_nonneg_right m (norm_nonneg (x n)),
    mul_nonneg (sub_nonneg.mpr l) (show 0≤ scale β x from Real.sqrt_nonneg _)]
theorem explicit_gap(β:ℝ){x:ℕ→ℂ}(hx:sqsum x)(h:Summable (q β x)):
    17*mass x≤638*energy β x:=by
  obtain ⟨a,c⟩:=endpoint β h
  have q0:0≤ scale β x:=Real.sqrt_nonneg _
  have c':‖x 1‖≤1*scale β x:=by linarith only [c,q0]
  have d:‖x 2‖≤3*scale β x:=by linarith only [next_bound β h 0,a]
  have e:‖x 3‖≤2*scale β x:=by linarith only [next_bound β h 1,c']
  have head:∑i∈range 4,‖x i‖^2≤18*energy β x:=by
    simp only [sum_range_succ,sum_range_zero,zero_add]
    nlinarith only [scale_sq β x,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr a,
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr c',(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr d,
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr e]
  have t:=high_spin_tail β hx h 4
  norm_num [weight,spin] at t
  have tail0:0≤∑'n:ℕ,‖x (n+4)‖^2:=tsum_nonneg (fun n=>sq_nonneg _)
  have lam1:1≤lam β^2:=by unfold lam;nlinarith [sq_nonneg β,sq_nonneg (β^2)]
  have total:=hx.sum_add_tsum_nat_add 4
  change (∑i∈range 4,‖x i‖^2)+(∑'n:ℕ,‖x (n+4)‖^2)=mass x at total
  nlinarith only [total,head,t,mul_nonneg (sub_nonneg.mpr lam1) tail0]
#print axioms endpoint
#print axioms explicit_gap
end
end LQG.Canonical.SingleLoop.FullForm
