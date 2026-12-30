import LQG.SpinFoam.MagneticAzimuth

/-! Exact magnetic diagonalization of the coherent polynomial CP¹
numerator under any radial multiplier, followed by a binomial, spin-uniform
bound. No approximation to the boost phase or orientation inputs is used. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Finset
open scoped ComplexConjugate BigOperators
noncomputable section

def coeff (n k:ℕ) (a b:ℂ):ℂ:=(n.choose k:ℂ)*a^(n-k)*b^k
def diagonalPoly (n:ℕ) (a b c d:ℂ) (t:ℝ):ℂ:=
  ∑k ∈ range (n+1),coeff n k a b*coeff n k c d*(t:ℂ)^k

theorem binomial (a b z:ℂ)(n:ℕ): (a+b*z)^n=∑k ∈ range (n+1),coeff n k a b*z^k :=by
  rw [add_comm,add_pow];apply sum_congr rfl;intro k hk;simp [coeff,mul_pow];ring

theorem project_integral (F:ℝ→ℂ) (a b c d:ℂ) (n:ℕ)
    (H:∀k ≤ n,∀l ≤ n,Integrable (mode F k l)) :
    (∫z:ℂ,F (‖z‖^2)*(a+b*conj z)^n*(c+d*z)^n)=∫z:ℂ,F (‖z‖^2)*diagonalPoly n a b c d (‖z‖^2) := by
  classical
  let S:=range (n+1)
  let coefPair (k l:ℕ):=coeff n k a b*coeff n l c d
  have lev {k:ℕ} (h:k∈S):k ≤ n:=by simpa [S,Nat.lt_succ_iff] using h
  have I(k:ℕ)(hk:k∈S)(l:ℕ)(hl:l∈S):Integrable (fun z=>coefPair k l*mode F k l z):=(H _ (lev hk) _ (lev hl)).const_mul _
  have point(z:ℂ):F (‖z‖^2)*(a+b*conj z)^n*(c+d*z)^n =
      ∑k ∈ S,∑l ∈ S,coefPair k l*mode F k l z:=by
    simp only [binomial,S,mul_sum,sum_mul];rw [sum_comm];apply sum_congr rfl;intro k _
    apply sum_congr rfl;intro l _;unfold coefPair mode;ring
  simp_rw [point]
  rw [integral_finsetSum S (fun k hk => integrable_finsetSum S (I k hk))]
  have inner (k:ℕ)(hk:k∈S): (∫z:ℂ,∑l ∈ S,coefPair k l*mode F k l z)=∫z:ℂ,coefPair k k*mode F k k z:=by
    rw [integral_finsetSum S (I k hk),sum_eq_single k]
    · intro l hl hne;rw [integral_const_mul,mode_offdiagonal F hne.symm,mul_zero]
    · intro hk';contradiction
  rw [sum_congr rfl inner,←integral_finsetSum S (fun k hk=>I k hk k hk)]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro z
  simp only [S,coefPair,mode_diagonal,diagonalPoly,mul_sum,ofReal_pow]
  apply sum_congr rfl;intro k _;ring

theorem chooseTerm {t:ℝ} (ht:0 ≤ t) (n:ℕ) {k:ℕ} (hk:k ≤ n) :
    (n.choose k:ℝ)*t^k ≤ (1+t)^n := by
  rw [add_comm,add_pow]
  simpa only [one_pow,mul_one,mul_comm] using
    (single_le_sum (f:=fun j:ℕ=>t^j*1^(n-j)*(n.choose j:ℝ)) (fun i _ =>by positivity) (mem_range.mpr (by omega:k < n+1)))

theorem diagonal_bound (n:ℕ) (a b c d:ℂ)(h:‖a*c‖+‖b*d‖ ≤ 1) {t:ℝ}(ht:0 ≤ t):
    ‖diagonalPoly n a b c d t‖ ≤ (1+t)^n :=by
  let V(k:ℕ):ℝ:=(n.choose k:ℝ)*‖a*c‖^(n-k)*‖b*d‖^k
  have coef(k:ℕ):0 ≤ V k:=by unfold V;positivity
  have mag(k:ℕ):‖coeff n k a b*coeff n k c d*(t:ℂ)^k‖=((n.choose k:ℝ)*t^k)*V k:=by
    simp only [V,coeff,norm_mul,norm_pow,norm_natCast,norm_real,Real.norm_of_nonneg ht,mul_pow];ring
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑k ∈ range (n+1),(1+t)^n*V k := sum_le_sum fun k hk=> by
      rw [mag];exact mul_le_mul_of_nonneg_right (chooseTerm ht n (by simpa [Nat.lt_succ_iff] using hk)) (coef k)
    _ = (1+t)^n*(‖a*c‖+‖b*d‖)^n :=by
      rw [add_comm ‖a*c‖,add_pow ‖b*d‖ ‖a*c‖ n,mul_sum]
      apply sum_congr rfl;intro k _;unfold V;ring
    _ ≤ _ :=mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h)

#print axioms project_integral
#print axioms diagonal_bound
end
end LQG.SpinFoam.Magnetic
