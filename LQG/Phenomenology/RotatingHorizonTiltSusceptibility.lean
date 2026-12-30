import LQG.Phenomenology.RotatingHorizonAllColorTilt

/-! # Magnetic response of an entire puncture multiplet
Keeping all m=−a,−a+2,…,a is essential: the zero-field linear response
cancels. A bound uniform even for large aη controls the residual high-spin
susceptibility before the all-colour sum is taken. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset
noncomputable section

private theorem exp_linear_bound(x:ℝ):exp x≤1+x+2*x^2*exp |x|:=by
  have he:=one_le_exp (abs_nonneg x)
  have hh: x^2≤ x^2*exp |x|:=le_mul_of_one_le_right (sq_nonneg _) he
  by_cases h:|x|≤1
  · have h1:exp x-1-x≤x^2:=(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
    linarith only [h1,hh,mul_nonneg (sq_nonneg x) (exp_pos |x|).le]
  · have h1:1≤|x|:=(lt_of_not_ge h).le
    have h2:1≤x^2:=by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h1 2
    have h3:|x|≤x^2:=by simpa [←sq] using le_mul_of_one_le_right (abs_nonneg x) h1
    have he':exp |x|≤x^2*exp |x|:=le_mul_of_one_le_left (exp_pos _).le h2
    linarith only [exp_le_exp.mpr (le_abs_self x),neg_le_abs x,h3,hh,he']

theorem magnetic_zero (a:ℕ):∑m∈range (a+1),magnetic a m=0:=by
  have flip:=sum_range_reflect (magnetic a) (a+1);simp only [Nat.add_sub_cancel] at flip
  have F:∑m∈range (a+1),magnetic a (a-m)= -∑m∈range (a+1),magnetic a m:=by
    rw [←sum_neg_distrib];apply sum_congr rfl;intro i hi
    unfold magnetic;rw [Nat.cast_sub (show i≤a by have:=mem_range.mp hi;omega)];ring
  linarith only [F,flip]

theorem character_quadratic {η:ℝ}(hη:0≤η)(a:ℕ):
    tiltCharacter η a ≤ ((a:ℝ)+1)*(1+2*η^2*a^2*exp (η*a)):=by
  let B:=2*η^2*(a:ℝ)^2*exp (η*a)
  have bnd (m:ℕ)(hm:m∈range (a+1)):exp (η*magnetic a m)≤(1+B)+η*magnetic a m:=by
    have hm':(m:ℝ)≤a:=by exact_mod_cast (show m≤a by have:=mem_range.mp hm;omega)
    have hi:|magnetic a m|≤(a:ℝ):=by unfold magnetic;rw [abs_le];constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m]
    have hs:(magnetic a m)^2≤(a:ℝ)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    have he:exp |η*magnetic a m|≤exp (η*a):=by rw [abs_mul,abs_of_nonneg hη];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hη)
    have H:=mul_le_mul (mul_le_mul_of_nonneg_left hs (sq_nonneg η)) he (exp_pos _).le (by positivity)
    have E:=exp_linear_bound (η*magnetic a m);rw [mul_pow] at E;unfold B;linarith only [H,E]
  calc _≤∑m∈range (a+1),((1+B)+η*magnetic a m):=sum_le_sum bnd
       _=_:=by rw [sum_add_distrib,←mul_sum,magnetic_zero];simp [B];ring

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.character_quadratic
