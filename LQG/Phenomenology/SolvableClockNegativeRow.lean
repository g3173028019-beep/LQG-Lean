import LQG.Phenomenology.SolvableClockFullVolumeDomain
import Mathlib.Analysis.PSeries

/-! # No ℓ² solution of the actual regular Jacobi boundary row at energy −1
Self-adjointness of a spectral multiplication operator alone would not prove
that the finite volume difference expression selects its domain. At −1 a
real positive flux forces the regular solution to have squared amplitude at
least 1/N. This is a dense-range test at a negative spectral parameter, not
a claim that −1 is a physically allowed value of squared scalar momentum. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityVolume LQG.Phenomenology.QuantumDensity
open Real Complex Filter Set
noncomputable section

theorem minus_flux (n:ℕ): (1:ℝ)≤(U I n).re ∧ 0<(F I n).re:=by
  induction n with
  | zero=>simp [(origin I).1,(origin I).2]
  | succ n ih=>
      have H:=congrArg Complex.re (current_step I n)
      rw [show I^2= -1 from I_sq,neg_one_mul,neg_div,sub_neg_eq_add,add_re,show ((n:ℂ)+1)=(((n:ℝ)+1:ℝ):ℂ) by push_cast;rfl,div_ofReal_re] at H
      have hn:0<(n:ℝ)+1:=by positivity
      have hf0:0<(F I (n+1)).re:=by rw [H];positivity [ih.2,show 0<(U I n).re by linarith [ih.1]]
      have B:=congrArg Complex.re (position_step I n)
      rw [add_re,div_ofReal_re] at B
      exact ⟨by linarith [ih.1,div_pos hf0 (edge_pos (n+1))],hf0⟩

theorem neg_mode_floor (n:ℕ):1/((n:ℝ)+1)≤‖Dirichlet.mode I n‖^2:=by
  have H:=(minus_flux n).1
  change 1≤((siteWeight n:ℂ)*Dirichlet.mode I n).re at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hn:0<(n:ℝ)+1:=by positivity
  have hw:=LQG.Phenomenology.DensityWeyl.weight_pos n
  have Q:1≤siteWeight n*‖Dirichlet.mode I n‖:=H.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hw.le)
  have QQ:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) Q 2
  rw [one_pow,mul_pow,real_weight_square] at QQ;rw [div_le_iff₀ hn];linarith only [QQ]

theorem no_square_neg_mode:¬Summable (fun n=>‖Dirichlet.mode I n‖^2):=by
  intro H
  have h:=Summable.of_nonneg_of_le (fun n=>by positivity : ∀n:ℕ,0≤1/((n:ℝ)+1)) neg_mode_floor H
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add,Nat.cast_one] using h

theorem reg_negative_uniqueness (a:ℕ→ℂ)
    (a0:(off 0:ℂ)*a 1=((diag 0:ℂ)+1)*a 0)
    (an:∀n:ℕ,(off (n+1):ℂ)*a (n+2)=((diag (n+1):ℂ)+1)*a (n+1)-(off n:ℂ)*a n):
    ∀n,a n=a 0*Dirichlet.mode I n:=by
  intro n;induction n using Nat.twoStepInduction with
  | zero=>simp [Dirichlet.mode,statePoly]
  | one=>
      have H:=p0 I;rw [I_sq,sub_neg_eq_add] at H
      apply mul_left_cancel₀ (show (off 0:ℂ)≠0 by exact_mod_cast (off_pos _).ne')
      linear_combination a0 - a 0*H
  | more n ih ih'=>
      have H:=p2 I n;rw [I_sq,sub_neg_eq_add] at H
      have R:=an n;rw [ih,ih'] at R
      apply mul_left_cancel₀ (show (off (n+1):ℂ)≠0 by exact_mod_cast (off_pos _).ne')
      linear_combination R-a 0*H

theorem no_negative_row {a:ℕ→ℂ}
    (hh:Summable (fun n=>‖a n‖^2))
    (a0:(off 0:ℂ)*a 1=((diag 0:ℂ)+1)*a 0)
    (an:∀n:ℕ,(off (n+1):ℂ)*a (n+2)=((diag (n+1):ℂ)+1)*a (n+1)-(off n:ℂ)*a n):
    a=0:=by
  have E:=reg_negative_uniqueness a a0 an
  by_cases Z:a 0=0
  · funext n;rw [E,Z,zero_mul];rfl
  · exfalso
    apply no_square_neg_mode
    apply (hh.mul_left ((‖a 0‖^2)⁻¹)).congr
    intro n;rw [E n,norm_mul,mul_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr Z)),one_mul]

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.no_negative_row
