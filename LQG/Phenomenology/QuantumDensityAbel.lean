import LQG.Phenomenology.QuantumDensityToroidal
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Boundary control of the sLQC Weyl-series quotient
For |w|≤1 the adjacent losses of the positive binomial coefficients
are summable. Abel subtraction gives a continuous numerator for
(1-w)Fₙ(w), whose real part is strictly positive off w=1. Consequently
the true endpoint resolvent quotient has no hidden interior poles at
the band boundary. No spectral measure inversion is assumed here. -/
namespace LQG.Phenomenology.DensityWeyl
open Real Filter Set Finset
open scoped Topology
noncomputable section

def weight (n k:ℕ):ℝ:=wallis (n+k)*wallis k
def loss (n k:ℕ):ℝ:=weight n k-weight n (k+1)

theorem wallis_desc (n:ℕ):wallis (n+1)<wallis n:=by
  rw [wallis_step];have h:((n:ℝ)+1/2)/((n:ℝ)+1)<1:=(div_lt_one (by positivity)).mpr (by linarith)
  exact (mul_lt_mul_of_pos_right h (wallis_bounds n).1).trans_eq (one_mul _)

theorem loss_pos (n k:ℕ):0<loss n k:=by
  unfold loss weight;rw [show n+(k+1)=n+k+1 by omega];apply sub_pos.mpr
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (wallis_desc _) (wallis_desc _).le (wallis_bounds _).1 (wallis_bounds _).1.le

theorem loss_partial (n N:ℕ):(∑k∈range N,loss n k)=weight n 0-weight n N:=by
  induction N with
  | zero=>simp
  | succ N ih=>rw [sum_range_succ,ih];unfold loss;ring

theorem loss_sum (n:ℕ):Summable (loss n):=summable_of_sum_range_le (c:=weight n 0)
  (fun k=>(loss_pos n k).le) (fun N=>by rw [loss_partial];exact sub_le_self _ (mul_pos (wallis_bounds _).1 (wallis_bounds _).1).le)

theorem loss_budget (n:ℕ):(∑'k:ℕ,loss n k)≤weight n 0:=by
  apply le_of_tendsto (loss_sum n).hasSum.tendsto_sum_nat
  exact Eventually.of_forall (fun N=>by rw [loss_partial];exact sub_le_self _ (mul_pos (wallis_bounds _).1 (wallis_bounds _).1).le)

def circleTerm (n k:ℕ)(w:ℂ):ℂ:=(loss n k:ℂ)*w^(k+1)
def boundaryNumerator (n:ℕ)(w:ℂ):ℂ:=(weight n 0:ℂ)-∑' k:ℕ,circleTerm n k w

theorem circle_majorant (n k:ℕ){w:ℂ}(hw:‖w‖≤1):‖circleTerm n k w‖≤loss n k:=by
  rw [circleTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (loss_pos ..),norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw) (loss_pos ..).le).trans_eq (mul_one _)

theorem boundary_continuous (n:ℕ):ContinuousOn (boundaryNumerator n) {w:ℂ|‖w‖≤1}:=by
  apply continuousOn_const.sub
  apply continuousOn_tsum _ (loss_sum n) (fun k w hw=>circle_majorant n k hw)
  intro k;dsimp [circleTerm];fun_prop

theorem boundary_in_disk (n:ℕ){w:ℂ}(hw:‖w‖<1):
    boundaryNumerator n w=(1-w)*expansion n 0 w:=by
  have hs:=((series_sum n 0 hw).hasSum.sub (series_sum n 1 hw).hasSum).mul_left w
  have ht:(∑' k:ℕ,circleTerm n k w)=w*(expansion n 0 w-expansion n 1 w):=by
    apply HasSum.tsum_eq
    convert hs using 1 <;> try rfl
    funext k;change ((weight n k-weight n (k+1):ℝ):ℂ)*w^(k+1)=_
    simp only [Complex.ofReal_sub,add_zero];unfold coeff weight;rw [pow_succ];ring
  rw [boundaryNumerator,ht]
  change coeff n 0 - _ = _
  linear_combination -(first_term n hw)

theorem boundary_positive (n:ℕ){w:ℂ}(hw:‖w‖≤1)(hr:w.re<1):0<(boundaryNumerator n w).re:=by
  have hs:Summable (fun k=>circleTerm n k w):=(loss_sum n).of_norm_bounded (fun k=>circle_majorant n k hw)
  have hR:Summable (fun k=>(circleTerm n k w).re):=Complex.reCLM.summable hs
  have hle (k:ℕ):(circleTerm n k w).re≤loss n k:=(Complex.re_le_norm _).trans (circle_majorant n k hw)
  have h0:(circleTerm n 0 w).re<loss n 0:=by
    simp only [circleTerm,zero_add,pow_one,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (mul_lt_mul_of_pos_left hr (loss_pos ..)).trans_eq (mul_one _)
  have hstrict:(∑' k:ℕ,(circleTerm n k w).re)<∑' k:ℕ,loss n k:=by
    exact hR.tsum_lt_tsum (i:=0) hle h0 (loss_sum n)
  rw [boundaryNumerator,Complex.sub_re,Complex.ofReal_re,Complex.re_tsum hs]
  exact sub_pos.mpr (hstrict.trans_le (loss_budget n))

theorem disk_denominator {w:ℂ}(hw:‖w‖<1):expansion 0 0 w≠0:=by
  intro h
  have hp:=boundary_positive 0 hw.le ((Complex.re_le_norm _).trans_lt hw)
  rw [boundary_in_disk 0 hw,h,mul_zero,Complex.zero_re] at hp;exact (lt_irrefl _ hp)

end
end LQG.Phenomenology.DensityWeyl
#print axioms LQG.Phenomenology.DensityWeyl.boundary_positive
#print axioms LQG.Phenomenology.DensityWeyl.disk_denominator
