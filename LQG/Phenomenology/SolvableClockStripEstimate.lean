import LQG.Phenomenology.SolvableClockChiralTransfer

/-! # Uniform volume-mode bounds above any finite real momentum window
On a compact window bounded away from k=0, the power of N depends only
on the width of its imaginary strip, not on the real momentum energy.
The summable remainder has an explicit finite exponential prefactor. -/
namespace LQG.Phenomenology.ClockReturn.Dirichlet
open LQG.Phenomenology.DensityWeyl Complex Real
noncomputable section

def remainderCost (R:ℝ):ℝ:=2*R^2+R/2
def oscEnvelope (r R N:ℝ):ℝ:=(1/2+R)*N^(2*r)*Real.exp (2*remainderCost R*(1-1/N))

private theorem log_ratio {N:ℝ}(hN:1≤N):1/(2*N)≤Real.log (1+1/N):=by
  have h:0<N:=by linarith
  have h1:0<1+1/N:=by positivity
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos h1)
  rw [inv_eq_one_div];field_simp [h.ne',h1.ne'];nlinarith

private theorem envelope_grow {r R N:ℝ}(hr:0≤r)(hR:0≤R)(hN:1≤N):
    (1+r/N+remainderCost R/N^2)*oscEnvelope r R N≤oscEnvelope r R (N+1):=by
  let B:=remainderCost R
  have h:0<N:=by linarith
  have h1:0<N+1:=by positivity
  have hb:0≤B:=by dsimp [B,remainderCost];positivity
  have hlog:r/N≤Real.log (1+1/N)*(2*r):=by
    have H:=mul_le_mul_of_nonneg_right (log_ratio hN) (show 0≤2*r by positivity)
    convert! H using 1;ring
  have hinv:B/N^2≤2*B*(1/N-1/(N+1)):=by
    have H:N+1≤2*N:=by linarith
    field_simp [h.ne',h1.ne'];nlinarith [mul_nonneg hb (sub_nonneg.mpr H)]
  have hf:1+r/N+B/N^2≤(1+1/N)^(2*r)*Real.exp (2*B*(1/N-1/(N+1))):=by
    rw [Real.rpow_def_of_pos (by positivity),←Real.exp_add]
    linarith [Real.add_one_le_exp (Real.log (1+1/N)*(2*r)+2*B*(1/N-1/(N+1)))]
  have hx:0≤oscEnvelope r R N:=by dsimp [oscEnvelope];positivity
  apply (mul_le_mul_of_nonneg_right hf hx).trans_eq
  unfold oscEnvelope
  change (1+1/N)^(2*r)*Real.exp (2*B*(1/N-1/(N+1)))*((1/2+R)*N^(2*r)*Real.exp (2*B*(1-1/N)))=
    (1/2+R)*(N+1)^(2*r)*Real.exp (2*B*(1-1/(N+1)))
  calc
    _=(1/2+R)*((1+1/N)*N)^(2*r)*Real.exp ((2*B*(1/N-1/(N+1)))+(2*B*(1-1/N))):=by
      rw [Real.mul_rpow (by positivity) h.le,Real.exp_add];ring
    _=_:=by rw [show (1+1/N)*N=N+1 by field_simp,show 2*B*(1/N-1/(N+1))+2*B*(1-1/N)=2*B*(1-1/(N+1)) by ring]

theorem window_transfer {k:ℂ}{r R:ℝ}(him:|k.im|≤r)(hk:‖k‖≤R)(n:ℕ):
    pair (I*k) k n≤oscEnvelope r R ((n:ℝ)+1):=by
  have hr:0≤r:=(abs_nonneg _).trans him
  have hR:0≤R:=(norm_nonneg _).trans hk
  induction n with
  | zero=>
    unfold pair chiral;rw [(origin k).1,(origin k).2]
    simp only [Nat.cast_zero,zero_add,oscEnvelope,Real.one_rpow,one_div_one,sub_self,mul_zero,Real.exp_zero,mul_one]
    apply max_le <;> apply (norm_add_le _ _).trans <;> simpa using hk
  | succ n ih=>
    let N:ℝ:=(n:ℝ)+1
    have hN:1≤N:=by unfold N;linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hp:0<N:=by linarith
    have hC:2*‖k‖^2+‖k‖/2≤remainderCost R:=by unfold remainderCost;gcongr
    have hB:0≤remainderCost R:=by unfold remainderCost;positivity
    apply (oscillatory_step k n).trans
    push_cast;change _≤oscEnvelope r R (N+1)
    apply (le_trans _ (envelope_grow hr hR hN))
    apply mul_le_mul _ ih (pair_nonneg _ _ _) (by positivity)
    exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right him hp.le)) (div_le_div_of_nonneg_right hC (sq_nonneg N))

theorem window_mode {k:ℂ}{r R b:ℝ}(him:|k.im|≤r)(hk:‖k‖≤R)(hb:0<b)(hlo:b≤‖k‖)(n:ℕ):
    ‖mode k n‖≤((1/2+R)*Real.exp (2*remainderCost R)/b)*((n:ℝ)+1)^(2*r-1/2):=by
  let N:ℝ:=(n:ℝ)+1;have hN:0<N:=by unfold N;positivity
  have hR:0≤R:=(norm_nonneg _).trans hk
  have hB:0≤remainderCost R:=by unfold remainderCost;positivity
  have H:=((resolve_components (I*k) k n).2).trans (window_transfer him hk n)
  unfold U oscEnvelope at H
  simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos n)] at H
  have hw:siteWeight n=N^(1/2:ℝ):=by unfold siteWeight N;push_cast;rw [Real.sqrt_eq_rpow]
  have hx:1-1/N≤1:=by linarith [show 0≤1/N by positivity]
  have hE:Real.exp (2*remainderCost R*(1-1/N))≤Real.exp (2*remainderCost R):=by
    apply Real.exp_le_exp.mpr;simpa using mul_le_mul_of_nonneg_left hx (by positivity:0≤2*remainderCost R)
  rw [hw] at H
  have hmul:0<b*N^(1/2:ℝ):=by positivity
  apply (le_of_mul_le_mul_left (a:=b*N^(1/2:ℝ)) _ hmul)
  change _≤(b*N^(1/2:ℝ))*(((1/2+R)*Real.exp (2*remainderCost R)/b)*N^(2*r-1/2))
  calc
    _≤‖k‖*(N^(1/2:ℝ)*‖mode k n‖):=by rw [mul_assoc];gcongr
    _≤_:=H
    _≤(1/2+R)*N^(2*r)*Real.exp (2*remainderCost R):=by gcongr
    _=_:=by rw [show 2*r=(1/2:ℝ)+(2*r-1/2) by ring,Real.rpow_add hN];field_simp [hb.ne'];ring

end
end LQG.Phenomenology.ClockReturn.Dirichlet
#print axioms LQG.Phenomenology.ClockReturn.Dirichlet.window_mode
