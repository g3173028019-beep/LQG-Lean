import LQG.Phenomenology.SolvableClockDirichletFlux

/-! # Uniform small-energy continuation of the physical volume polynomials
For |k|≤r≤1, the true site polynomial obeys C(r) N^(4r−1/2).
The Dirichlet formulation prevents exponential-in-N losses, which
would not suffice for the physical positive volume moment domain. -/
namespace LQG.Phenomenology.ClockReturn.Dirichlet
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl
open Real
noncomputable section

def envelope (r N:ℝ):ℝ:=(1+1/r)*N^(4*r)

private theorem factor_bound {N r:ℝ}(hN:1≤N)(hr:0<r):
    1+2*r/N≤(1+1/N)^(4*r):=by
  have hNp:0<N:=by linarith
  have ht:0≤1/N:=by positivity
  have hlog:1/(2*N)≤log (1+1/N):=by
    apply le_trans _ (le_log_one_add_of_nonneg ht)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    field_simp [hNp.ne'];linarith
  rw [rpow_def_of_pos (by positivity)]
  calc
    _ ≤ exp (2*r/N):=by linarith [add_one_le_exp (2*r/N)]
    _ ≤ _:=exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hlog (by positivity:0≤4*r),show 1/(2*N)*(4*r)=2*r/N by ring])

private theorem grow {r N:ℝ}(hr:0<r)(hN:1≤N):
    (1+2*r/N)*envelope r N≤envelope r (N+1):=by
  have hNp:0<N:=by linarith
  unfold envelope
  calc
    _ ≤ (1+1/N)^(4*r)*((1+1/r)*N^(4*r)):=by gcongr;exact factor_bound hN hr
    _=(1+1/r)*((1+1/N)*N)^(4*r):=by rw [Real.mul_rpow (by positivity) hNp.le];ring
    _=_:=by rw [show (1+1/N)*N=N+1 by field_simp]

private theorem nrm_shift (n:ℕ):‖(n:ℂ)+1‖=(n:ℝ)+1:=by
  rw [show (n:ℂ)+1=(((n:ℝ)+1:ℝ):ℂ) by push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem transfer_bound {k:ℂ}{r:ℝ}(hr:0<r)(hr1:r≤1)(hk:‖k‖≤r)(n:ℕ):
    ‖U k n‖≤envelope r ((n:ℝ)+1) ∧ ‖F k n‖≤r*envelope r ((n:ℝ)+1):=by
  induction n with
  | zero=>
    rw [(origin _).1,(origin _).2];norm_num [envelope]
    constructor
    · positivity
    · field_simp [hr.ne'];nlinarith
  | succ n ih=>
    let N:ℝ:=(n:ℝ)+1
    let E:=envelope r N
    have hN:1≤N:=by dsimp [N];linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hNp:0<N:=by linarith
    have hE:0≤E:=by dsimp [E,envelope];positivity
    have htr:r/N≤1:=(div_le_one hNp).mpr (hr1.trans hN)
    have hf:‖F k (n+1)‖≤r*(1+r/N)*E:=by
      rw [current_step]
      calc
        _ ≤ ‖F k n‖+‖k^2*U k n/((n:ℂ)+1)‖:=norm_sub_le _ _
        _ ≤ r*E + r^2*E/N:=by rw [norm_div,norm_mul,norm_pow,nrm_shift];gcongr <;> first | exact ih.1 | exact ih.2
        _ = _:=by ring
    have he : N ≤ edge (n+1):=by unfold edge N;push_cast;linarith
    have hu:‖U k (n+1)‖≤(1+2*r/N)*E:=by
      rw [position_step]
      calc
        _ ≤ ‖U k n‖+‖F k (n+1)/(edge (n+1):ℂ)‖:=norm_add_le _ _
        _ ≤ E+(r*(1+r/N)*E)/N:=by
          rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (edge_pos _)]
          exact add_le_add ih.1 (div_le_div₀ (by positivity) hf hNp he)
        _ ≤ E+(r*2*E)/N:=by gcongr;linarith
        _ = _:=by ring
    have hg:=(grow hr hN)
    push_cast
    change _ ≤ envelope r (N+1) ∧ _ ≤ r*envelope r (N+1)
    refine ⟨hu.trans hg,hf.trans ?_⟩
    calc
      _ ≤ r*((1+2*r/N)*E):=by rw [←mul_assoc];gcongr <;> linarith
      _ ≤ _:=mul_le_mul_of_nonneg_left hg hr.le

theorem mode_bound {k:ℂ}{r:ℝ}(hr:0<r)(hr1:r≤1)(hk:‖k‖≤r)(n:ℕ):
    ‖mode k n‖≤(1+1/r)*((n:ℝ)+1)^(4*r-1/2):=by
  have hN:0<(n:ℝ)+1:=by positivity
  have hw:siteWeight n=((n:ℝ)+1)^(1/2:ℝ):=by unfold siteWeight;push_cast;rw [Real.sqrt_eq_rpow]
  have H:=(transfer_bound hr hr1 hk n).1
  unfold U envelope at H;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _),hw] at H
  apply (le_of_mul_le_mul_left (a:=((n:ℝ)+1)^(1/2:ℝ)) _ (rpow_pos_of_pos hN _))
  rw [show ((n:ℝ)+1)^(1/2:ℝ)*((1+1/r)*((n:ℝ)+1)^(4*r-1/2))=(1+1/r)*(((n:ℝ)+1)^(1/2:ℝ)*((n:ℝ)+1)^(4*r-1/2)) by ring,←rpow_add hN,show (1/2:ℝ)+(4*r-1/2)=4*r by ring]
  exact H

end
end LQG.Phenomenology.ClockReturn.Dirichlet
#print axioms LQG.Phenomenology.ClockReturn.Dirichlet.mode_bound
