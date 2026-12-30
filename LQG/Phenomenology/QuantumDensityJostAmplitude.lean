import LQG.Phenomenology.QuantumDensityThresholdSeries

/-! # The outward mode amplitude at the continuum energies
Factor the true large-volume toroidal mode by c_n. Uniform summability
of the discrete first differences, valid even on the unit circle,
gives the outgoing limiting amplitude. This is important: the original
power series cannot be bounded there by a geometric series. -/
namespace LQG.Phenomenology.DensityFlux
open LQG.Phenomenology.DensityWeyl
open Complex Real Filter Set Finset
open scoped Topology
noncomputable section

def dropC (k:ℕ):ℝ:=wallis k-wallis (k+1)
def shifted (n k:ℕ):ℝ:=wallis (n+k)/wallis n
def scalarNumerator (w:ℂ):ℂ:=1-∑'k:ℕ,(dropC k:ℂ)*w^(k+1)
def amplitude (w:ℂ):ℂ:=scalarNumerator w/(1-w)
def boundaryF (n:ℕ)(w:ℂ):ℂ:=boundaryNumerator n w/(1-w)

theorem dropC_nonneg (k:ℕ):0≤dropC k:=sub_nonneg.mpr (wallis_desc k).le

theorem dropC_exact (k:ℕ):dropC k=wallis k/(2*((k:ℝ)+1)):=by
  unfold dropC;rw [wallis_step];field_simp;ring

theorem dropC_sum:Summable dropC:=by
  have hs (n:ℕ):(∑k∈range n,dropC k)=wallis 0-wallis n:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [sum_range_succ,ih,dropC];ring
  apply summable_of_sum_range_le (c:=wallis 0) dropC_nonneg
  intro n;rw [hs];exact sub_le_self _ (wallis_bounds n).1.le

theorem shifted_range (n k:ℕ):0≤shifted n k ∧ shifted n k≤1:=by
  have hm:Antitone wallis:=antitone_nat_of_succ_le (fun n=>(wallis_desc n).le)
  exact ⟨div_nonneg (wallis_bounds _).1.le (wallis_bounds _).1.le,(div_le_one (wallis_bounds _).1).mpr (hm (Nat.le_add_right ..))⟩

theorem shifted_limit (k:ℕ):Tendsto (fun n:ℕ=>shifted n k) atTop (𝓝 1):=by
  induction k with
  | zero=>simpa [shifted,(wallis_bounds _).1.ne'] using (tendsto_const_nhds (f:=atTop) (x:=(1:ℝ)) : Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1))
  | succ k ih=>
    have hh:Tendsto (fun n:ℕ=>(n:ℝ)+((k:ℝ)+1)) atTop atTop:=(tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=((k:ℝ)+1)))
    have h:=((tendsto_const_nhds (x:=(1:ℝ))).sub (hh.const_div_atTop (1/2:ℝ))).mul ih
    norm_num at h;apply h.congr';filter_upwards with n
    unfold shifted;rw [show n+(k+1)=n+k+1 by omega,wallis_step (n+k)]
    push_cast;field_simp;ring

theorem adjacent_bound (n k:ℕ):0≤loss n k/wallis n ∧ loss n k/wallis n≤2*dropC k:=by
  have hm:wallis (n+k)≤wallis n:=(div_le_one (wallis_bounds n).1).mp (shifted_range n k).2
  have hp:=dropC_nonneg k
  have hn:= (wallis_bounds n).1
  have hd:dropC (n+k)≤wallis n/(2*((k:ℝ)+1)):=by
    rw [dropC_exact]
    exact div_le_div₀ hn.le hm (by positivity) (by push_cast;linarith [show 0≤(n:ℝ) by positivity])
  have hid:loss n k=wallis (n+k)*dropC k+dropC (n+k)*wallis (k+1):=by
    unfold loss weight dropC;rw [show n+(k+1)=n+k+1 by omega];ring
  refine ⟨div_nonneg (loss_pos n k).le hn.le,(div_le_iff₀ hn).mpr ?_⟩
  rw [hid]
  have h₁:=mul_le_mul_of_nonneg_right hm hp
  have h₂:=mul_le_mul hd (wallis_desc k).le (wallis_bounds _).1.le (by positivity)
  have he:wallis n/(2*((k:ℝ)+1))*wallis k=wallis n*dropC k:=by rw [dropC_exact];ring
  rw [he] at h₂;linarith

theorem adjacent_limit (k:ℕ):Tendsto (fun n:ℕ=>loss n k/wallis n) atTop (𝓝 (dropC k)):=by
  have h:=((shifted_limit k).mul_const (wallis k)).sub ((shifted_limit (k+1)).mul_const (wallis (k+1)))
  simp only [one_mul] at h;apply h.congr';filter_upwards with n;unfold shifted loss weight;ring

theorem normalized_numerator {w:ℂ}(hw:‖w‖≤1):
    Tendsto (fun n=>boundaryNumerator n w/(wallis n:ℂ)) atTop (𝓝 (scalarNumerator w)):=by
  let g:=fun n k:ℕ=>((loss n k/wallis n:ℝ):ℂ)*w^(k+1)
  have ht:Tendsto (fun n=>∑'k:ℕ,g n k) atTop (𝓝 (∑'k:ℕ,(dropC k:ℂ)*w^(k+1))):=by
    apply tendsto_tsum_of_dominated_convergence (bound:=fun k=>2*dropC k) (dropC_sum.mul_left 2)
    · intro k;exact (((Complex.continuous_ofReal.tendsto _).comp (adjacent_limit k)).mul_const _)
    · apply Eventually.of_forall;intro n k
      unfold g;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (adjacent_bound n k).1,norm_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw) (adjacent_bound n k).1).trans ((mul_one _).le.trans (adjacent_bound n k).2)
  have h:=(tendsto_const_nhds (x:=(1:ℂ))).sub ht;apply h.congr';filter_upwards with n
  have hn:(wallis n:ℂ)≠0:=by exact_mod_cast (wallis_bounds n).1.ne'
  change 1-∑'k,g n k=boundaryNumerator n w/(wallis n:ℂ)
  unfold boundaryNumerator;rw [sub_div,←tsum_div_const];congr 1
  · have hz:weight n 0=wallis n:=by simp [weight,show wallis 0=1 by norm_num [wallis,Nat.centralBinom]]
    rw [hz,div_self hn]
  · apply tsum_congr;intro k;unfold g circleTerm;push_cast;ring

theorem normalized_mode {w:ℂ}(hw:‖w‖≤1):
    Tendsto (fun n=>boundaryF n w/(wallis n:ℂ)) atTop (𝓝 (amplitude w)):=by
  apply ((normalized_numerator hw).div_const (1-w)).congr';filter_upwards with n;unfold boundaryF;ring

end
end LQG.Phenomenology.DensityFlux
#print axioms LQG.Phenomenology.DensityFlux.normalized_mode
