import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Toroidal Fourier–Weyl modes for the actual sLQC Jacobi coefficients
Put z=(q+q⁻¹)/2, |q|<1. Expanding the two inverse square roots in
the Heine kernel gives qⁿ Σₖ cₙ₊ₖ cₖ q²ᵏ with cₖ=binom(2k,k)/4ᵏ.
Here the coefficient recursion and the infinite-series, half-integer
Legendre equation are proved algebraically, without importing a
spectral-measure formula. Compare DLMF §14.19, Craig 1207.5601. -/
namespace LQG.Phenomenology.DensityWeyl
open Real Filter
open scoped Topology
noncomputable section

def wallis (n:ℕ):ℝ:=(n.centralBinom:ℝ)/4^n

theorem wallis_step (n:ℕ):wallis (n+1)=((n:ℝ)+1/2)/((n:ℝ)+1)*wallis n:=by
  have hc:((n:ℝ)+1)*((n+1).centralBinom:ℝ)=2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ):=by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold wallis;rw [pow_succ];field_simp;linear_combination 2*hc

theorem wallis_bounds (n:ℕ):0<wallis n ∧ wallis n≤1:=by
  induction n with
  | zero=>norm_num [wallis,Nat.centralBinom]
  | succ n ih=>
    rw [wallis_step]
    have h:((n:ℝ)+1/2)/((n:ℝ)+1)≤1:=(div_le_one (by positivity)).mpr (by linarith)
    exact ⟨mul_pos (by positivity) ih.1,(mul_le_mul_of_nonneg_right h ih.1.le).trans (by simpa using ih.2)⟩

def coeff (n k:ℕ):ℂ:=(wallis (n+k)*wallis k:ℝ)
def expansion (n d:ℕ)(w:ℂ):ℂ:=∑' k:ℕ,coeff n (k+d)*w^k

theorem coeff_bound (n k:ℕ):‖coeff n k‖≤1:=by
  simp only [coeff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (wallis_bounds _).1 (wallis_bounds _).1)]
  exact (mul_le_mul_of_nonneg_right (wallis_bounds _).2 (wallis_bounds _).1.le).trans (by simpa using (wallis_bounds k).2)

theorem series_majorant (n d k:ℕ)(w:ℂ):‖coeff n (k+d)*w^k‖≤‖w‖^k:=by
  rw [norm_mul,norm_pow];simpa using mul_le_mul_of_nonneg_right (coeff_bound n (k+d)) (pow_nonneg (norm_nonneg w) k)

theorem series_sum (n d:ℕ){w:ℂ}(hw:‖w‖<1):Summable (fun k:ℕ=>coeff n (k+d)*w^k):=
  (summable_geometric_of_lt_one (norm_nonneg w) hw).of_norm_bounded (fun k=>series_majorant n d k w)

theorem series_bound (n d:ℕ){w:ℂ}(hw:‖w‖<1):‖expansion n d w‖≤(1-‖w‖)⁻¹:=by
  have ht:=(summable_geometric_of_lt_one (norm_nonneg w) hw)
  have hs:=ht.of_nonneg_of_le (fun k=>norm_nonneg _) (fun k=>series_majorant n d k w)
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_mono ht (fun k=>series_majorant n d k w)).trans_eq (tsum_geometric_of_lt_one (norm_nonneg w) hw))

theorem first_term (n:ℕ){w:ℂ}(hw:‖w‖<1):expansion n 0 w=coeff n 0+w*expansion n 1 w:=by
  unfold expansion;rw [(series_sum n 0 hw).tsum_eq_zero_add]
  simp only [pow_zero,mul_one,add_zero];congr 1
  rw [←tsum_mul_left];apply tsum_congr;intro k;rw [pow_succ];ring

theorem coefficient_rec (n k:ℕ):
  ((n:ℂ)+1)*(coeff (n+1) (k+1)+coeff (n+1) k)=
  ((n:ℂ)+3/2)*coeff (n+2) k+((n:ℂ)+1/2)*coeff n (k+1):=by
  have h:((n:ℝ)+1)*(wallis (n+1+(k+1))*wallis (k+1)+wallis (n+1+k)*wallis k)=
     ((n:ℝ)+3/2)*(wallis (n+2+k)*wallis k)+((n:ℝ)+1/2)*(wallis (n+(k+1))*wallis (k+1)):=by
    rw [show n+1+(k+1)=n+1+k+1 by omega,show n+2+k=n+1+k+1 by omega,show n+(k+1)=n+1+k by omega,wallis_step (n+1+k),wallis_step k]
    push_cast;field_simp;ring
  unfold coeff;simpa only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,Complex.ofReal_ofNat] using congrArg Complex.ofReal h

theorem row (n:ℕ){w:ℂ}(hw:‖w‖<1):
  ((n:ℂ)+1)*(1+w)*expansion (n+1) 0 w=
    ((n:ℂ)+3/2)*w*expansion (n+2) 0 w+((n:ℂ)+1/2)*expansion n 0 w:=by
  have hs:=((series_sum (n+1) 1 hw).hasSum.add (series_sum (n+1) 0 hw).hasSum).mul_left ((n:ℂ)+1)
  have hh:=((series_sum (n+2) 0 hw).hasSum.mul_left ((n:ℂ)+3/2)).add ((series_sum n 1 hw).hasSum.mul_left ((n:ℂ)+1/2))
  have he:((n:ℂ)+1)*(expansion (n+1) 1 w+expansion (n+1) 0 w)=
      ((n:ℂ)+3/2)*expansion (n+2) 0 w+((n:ℂ)+1/2)*expansion n 1 w:=by
    apply HasSum.unique hs
    convert hh using 1 <;> try rfl
    funext k;simp only [add_zero];linear_combination w^k*(coefficient_rec n k)
  have base:((n:ℂ)+1)*coeff (n+1) 0=((n:ℂ)+1/2)*coeff n 0:=by
    have hr:((n:ℝ)+1)*(wallis (n+1)*wallis 0)=((n:ℝ)+1/2)*(wallis n*wallis 0):=by rw [wallis_step];field_simp
    unfold coeff;simp only [add_zero];simpa only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,Complex.ofReal_ofNat] using congrArg Complex.ofReal hr
  linear_combination w*he+base+((n:ℂ)+1)*(first_term (n+1) hw)-((n:ℂ)+1/2)*(first_term n hw)

def mode (q:ℂ)(n:ℕ):ℂ:=q^n*expansion n 0 (q^2)
def joukowski (q:ℂ):ℂ:=(q+q⁻¹)/2

theorem mode_row {q:ℂ} (h0:q≠0) (hq:‖q‖<1) (n:ℕ):
  2*((n:ℂ)+1)*(joukowski q)*mode q (n+1)=((n:ℂ)+3/2)*mode q (n+2)+((n:ℂ)+1/2)*mode q n:=by
  have hw:‖q^2‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have he:2*((n:ℂ)+1)*joukowski q*q=((n:ℂ)+1)*(1+q^2):=by
    unfold joukowski;field_simp;ring
  unfold mode
  calc
    _ = q^n*(((n:ℂ)+1)*(1+q^2)*expansion (n+1) 0 (q^2)):=by
      rw [pow_succ (n:=n),←he];ring
    _ = _:=by rw [row n hw,show q^(n+2)=q^n*q^2 by rw [pow_add]];ring

end
end LQG.Phenomenology.DensityWeyl
#print axioms LQG.Phenomenology.DensityWeyl.mode_row
