import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Kinematic Fourier estimate for a volume expectation
In the even, zero-excised sector v=±4N of (30), the holonomy wave has
cos(2Nb) coefficients ψ_N/√N. Finite ⟨|v|⟩ means the corresponding
Fourier energy vector √N ψ_N is in ℓ². This telescoping kernel proves
the required half-Hölder bound uniformly, without differentiating a
pointwise Fourier expansion or assuming absolute derivative convergence. -/
namespace LQG.Phenomenology.TRFourier
open Finset Real
noncomputable section

def harmonic (n:ℕ):ℝ:=n+1
def value (b:ℝ)(n:ℕ):ℝ:=Real.cos (2*harmonic n*b)/harmonic n
def diff (b c:ℝ)(n:ℕ):ℝ:=value b n-value c n
def cap (d:ℝ)(n:ℕ):ℝ:=1/(1+harmonic n*d)

theorem harm_pos(n:ℕ):0<harmonic n:=by unfold harmonic;positivity
theorem harm_succ(n:ℕ):harmonic (n+1)=harmonic n+1:=by unfold harmonic;push_cast;ring
theorem diff_short (b c:ℝ)(n:ℕ):|diff b c n|≤2*|b-c|:=by
  let N:=harmonic n
  have h:=Real.abs_cos_sub_cos_le (2*N*b) (2*N*c)
  change |Real.cos (2*N*b)/N-Real.cos (2*N*c)/N|≤_
  rw [←sub_div,abs_div,abs_of_pos (harm_pos _),div_le_iff₀ (harm_pos _)]
  rw [show 2*N*b-2*N*c=2*N*(b-c) by ring,abs_mul,abs_of_pos (mul_pos (by norm_num) (harm_pos _))] at h
  linarith

theorem diff_long (b c:ℝ)(n:ℕ):|diff b c n| *harmonic n≤2:=by
  rw [diff,value,value,←sub_div,abs_div,abs_of_pos (harm_pos _),div_mul_cancel₀ _ (harm_pos _).ne']
  rw [abs_le];constructor <;> linarith [Real.cos_le_one (2*harmonic n*b),Real.cos_le_one (2*harmonic n*c),Real.neg_one_le_cos (2*harmonic n*b),Real.neg_one_le_cos (2*harmonic n*c)]

theorem term_telescope {b c:ℝ}(hd:|b-c|≤1)(n:ℕ):
    (diff b c n)^2≤32*|b-c| *(cap |b-c| n-cap |b-c| (n+1)):=by
  let d:=|b-c|; let N:=harmonic n;let G:=|diff b c n|
  have nd:0≤d:=abs_nonneg _; have hn:0<N:=harm_pos _
  have m:0<1+N*d:=by positivity
  have j:0<1+(N+1)*d:=by positivity
  have hg:0≤G:=abs_nonneg _
  have hs:G≤2*d:=diff_short ..;have hl:G*N≤2:=diff_long ..
  have mg:G≤4*d/(1+N*d):=by
    apply (le_div_iff₀ m).mpr;nlinarith [mul_nonneg (sub_nonneg.mpr hl) nd]
  have vd:1+(N+1)*d≤2*(1+N*d):=by change d≤1 at hd;nlinarith [mul_nonneg hn.le nd]
  have dif:cap d n-cap d (n+1)=d/((1+N*d)*(1+(N+1)*d)):=by
    unfold cap;rw [harm_succ];change 1/(1+N*d)-1/(1+(N+1)*d)=_;field_simp;ring
  change _≤32*d*(cap d n-cap d (n+1))
  rw [dif,←sq_abs];calc
    G^2≤(4*d/(1+N*d))^2:=pow_le_pow_left₀ hg mg 2
    _≤_:=by
      rw [div_pow,show 32*d*(d/((1+N*d)*(1+(N+1)*d)))=(32*d^2)/((1+N*d)*(1+(N+1)*d)) by ring]
      apply (div_le_div_iff₀ (sq_pos_of_pos m) (mul_pos m j)).mpr
      have h:=mul_le_mul_of_nonneg_left vd (show 0≤16*d^2*(1+N*d) by positivity)
      nlinarith only [h]

theorem range_bound {b c:ℝ}(hd:|b-c|≤1)(J:ℕ):∑i∈range J,(diff b c i)^2≤32*|b-c|:=by
  let d:=|b-c|
  have h(n:ℕ):∑i∈range n,(diff b c i)^2≤32*d*(cap d 0-cap d n):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have l:(diff b c n)^2≤32*d*(cap d n-cap d (n+1)):=term_telescope hd n
      rw [sum_range_succ];linarith only [ih,l]
  have a:cap d 0≤1:=by
    unfold cap;have p:0≤harmonic 0*d:=mul_nonneg (harm_pos _).le (abs_nonneg _)
    apply (div_le_one (by linarith)).mpr;linarith
  have z:0≤cap d J:=by unfold cap d;positivity [harm_pos J]
  apply (h J).trans;change _≤32*d
  nlinarith [mul_nonneg (abs_nonneg (b-c)) (sub_nonneg.mpr (show cap d 0-cap d J≤1 by linarith))]

theorem total_bound {b c:ℝ}(hd:|b-c|≤1):∑'n,(diff b c n)^2≤32*|b-c|:=
  Real.tsum_le_of_sum_range_le (fun _=>sq_nonneg _) (range_bound hd)

end
end LQG.Phenomenology.TRFourier
#print axioms LQG.Phenomenology.TRFourier.total_bound
