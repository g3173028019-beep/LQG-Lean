import LQG.Phenomenology.HorizonDiffusionModes
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Crossover at level of the order of square root of puncture number
For 2n individually labelled half-spin punctures take K=k+2→∞ and
n/K²→τ>0. After removing the unrestricted exponential 4ⁿ and K⁻³
boundary factor, the exact finite-level vacuum count converges to a
nontrivial sum of Gaussian modes. A global summable majorant controls
modes whose index grows together with level; a Taylor series at a
single fixed eigenvalue would not justify this conclusion.
-/
namespace LQG.Phenomenology.Horizon.Diffusion
open LQG.Phenomenology.Horizon Real Filter Set
open scoped Topology BigOperators
noncomputable section

def tail (τ:ℝ) (j:ℕ) := alpha j^2*exp (-2*τ)^j
def profile (τ:ℝ) := 4*∑'j:ℕ,alpha j^2*exp (-τ*alpha j^2)

theorem tail_summable {τ:ℝ} (hτ:0<τ):Summable (tail τ):=by
  let q:=exp (-2*τ)
  have hq:‖q‖<1:=by dsimp [q];rw [abs_of_pos (exp_pos _),exp_lt_one_iff];linarith
  have h0:=summable_geometric_of_norm_lt_one hq
  have h1:=(summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (2:ℝ)
  have h2:=summable_pow_mul_geometric_of_norm_lt_one 2 hq
  apply (((h2.add h1).add h0).mul_left (π^2)).congr
  intro j
  dsimp only [tail,alpha,q,Pi.add_apply,pow_one];ring

theorem mode_domination {k n j:ℕ} {τ:ℝ} (hτ:0<τ) (hs:τ/2≤(n:ℝ)/(size k)^2) :
    ‖diffMode k n j‖≤tail τ j := by
  let K:=size k;let a:=alpha j; let b:=phase k (j+1)
  have hK:0<K:=size_pos _;have ha:0<a:=alpha_pos _
  have hrep : b=a/K:=phase_rep _ _
  have hb:0<b:=hrep ▸ div_pos ha hK
  have ht:0≤tail τ j:=by unfold tail;positivity
  by_cases hj:2*(j+1)<k+2
  · have hI:b<π/2:=by
      have hh:(2:ℝ)*((j:ℝ)+1)<(k:ℝ)+2:=by exact_mod_cast hj
      rw [hrep,div_lt_div_iff₀ hK (by norm_num)]
      change ((j:ℝ)+1)*π*2<π*((k:ℝ)+2)
      nlinarith [mul_lt_mul_of_pos_left hh pi_pos]
    have hc:0≤cos b:=(cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hI⟩).le
    have hsine:K^2*sin b^2≤a^2:=by
      have hd:K^2*sin b^2≤K^2*(a/K)^2:=mul_le_mul_of_nonneg_left
        (by simpa [←hrep] using sin_sq_le_sq (x:=b)) (sq_nonneg K)
      calc _≤_:=hd
           _=a^2:=by field_simp [hK.ne']
    have hcos:cos b≤exp (-(2/π^2)*b^2):=by
      have hclean:|b|≤π:=by rw [abs_of_pos hb];linarith [pi_pos]
      have h0:=cos_le_one_sub_mul_cos_sq hclean
      linarith [add_one_le_exp (-(2/π^2)*b^2)]
    have hp:cos b ^ (2*n)≤ exp (-2*τ)^j:=by
      apply (pow_le_pow_left₀ hc hcos (2*n)).trans
      rw [←exp_natCast_mul,←exp_natCast_mul,exp_le_exp]
      have hid: (↑(2*n):ℝ)*(-(2/π^2)*b^2)= -4*((n:ℝ)/K^2)*((j:ℝ)+1)^2:=by
        rw [hrep];unfold a alpha;push_cast;field_simp [pi_ne_zero,hK.ne'];ring
      rw [hid]
      have hq : (j:ℝ)≤((j:ℝ)+1)^2:=by nlinarith [sq_nonneg (j:ℝ),show (0:ℝ)≤j by positivity]
      nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ((j:ℝ)+1)),mul_le_mul_of_nonneg_left hq hτ.le]
    unfold diffMode leftMode
    rw [ite_eq_left hj]
    change ‖K^2*(sin b^2*cos b^(2*n))‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_assoc]
    exact mul_le_mul hsine hp (pow_nonneg hc _) (sq_nonneg a)
  · simp [diffMode,leftMode,hj,ht]

/-- Simultaneous spectral/area limit, for any cofinal schedule. -/
theorem diffusive_horizon_count {ι:Type*} {l:Filter ι} {k n:ι→ℕ}
    (hk:Tendsto k l atTop) {τ:ℝ} (hτ:0<τ)
    (hn:Tendsto (fun i=>(n i:ℝ)/(size (k i))^2) l (𝓝 τ)) :
    Tendsto (fun i=>size (k i)^3*((channels (k i) (2*n i) 0:ℝ)/4^(n i))) l (𝓝 (profile τ)):=by
  have hw:=hn.eventually_const_lt (show τ/2<τ by linarith)
  have ht:=tendsto_tsum_of_dominated_convergence (tail_summable hτ)
    (fun j=>diffusive_mode hk hn j)
    (hw.mono (fun i hi j=>mode_domination hτ hi.le))
  apply (ht.const_mul (4:ℝ)).congr'
  filter_upwards [hw] with i hi
  apply (exact_packet (k i) (n i) ?_).symm
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_div] at hi
  linarith

end
end LQG.Phenomenology.Horizon.Diffusion

#print axioms LQG.Phenomenology.Horizon.Diffusion.diffusive_horizon_count
