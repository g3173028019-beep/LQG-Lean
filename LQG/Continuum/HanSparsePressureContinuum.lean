import LQG.Continuum.HanDyadicPressureRecovery
import Mathlib.Analysis.Normed.Group.Tannery
/-! A sparse set of physical measurements suffices. Assume convergence
of the neighboring-box ratios only on one dyadic tower and positivity
of the limiting *first* ratio. No absolute partition is given or fit.
Then every dyadic limiting ratio is positive and the original sequence,
not a further subsequence, has a definite absolute anchor. -/
noncomputable section
open Filter Real Finset
open scoped Topology NNReal
namespace LQG.Continuum.HanCubeReadout
open HanBulk CenterResidue Pocket
theorem tower_budget {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k j:ℕ,
 let S:=increments k m t g h j;let G:=anchor k m t g h
 0≤S ∧ S≤16*(15:ℝ)^j*G:=by
 filter_upwards [splitting ht nt g hp,doubled_test ht nt g hp,compensated_even_floor ht nt g hp] with m bal trap floor
 intro k j
 let G:=fun i=>anchor (tower k i) m t g h
 have bound(i):G i≤(15:ℝ)^i*G 0:=by
   induction i with
   | zero=>simp
   | succ i ih=>
     have Q:=bal (tower k i) 1;have P:=(trap (tower k i)).1
     norm_num at Q
     change G (i+1)≤_;change _=16*G i-G (i+1) at Q
     change G i≤cost (tower k i) m 1 t g h at P
     rw [pow_succ];nlinarith only [Q,P,ih]
 have pos:0≤G j:=Real.log_nonneg (floor ..)
 have q:=trap (tower k j)
 change 0≤cost (tower k j) m 1 t g h ∧ _
 refine ⟨pos.trans q.1,?_⟩
 change cost (tower k j) m 1 t g h≤16*(15:ℝ)^j*G 0
 nlinarith only [q.2,bound j]
/-- Sufficient data: one pressure-free number for each of C,2C,4C,...
at each cutoff. The nonvanishing of the first limiting measurement
propagates to the others; their scale sum fixes G absolutely. -/
theorem sparse_anchor {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k cut:ℕ→ℕ)(cofinal:Tendsto cut atTop atTop)(r:ℕ→ℝ)
 (R:∀j,Tendsto (fun s=>ratio (tower (k s) j) (cut s) 1 t g h) atTop (𝓝 (r j)))
 (first:0<r 0):
 (∀j,0<r j) ∧
 Tendsto (fun s=>anchor (k s) (cut s) t g h) atTop
     (𝓝 (∑'j:ℕ,(-log (r j))/(16:ℝ)^(j+1))):=by
 let G:=fun s=>anchor (k s) (cut s) t g h
 let S:=fun s j=>increments (k s) (cut s) t g h j
 let sample:=fun s j=>ratio (tower (k s) j) (cut s) 1 t g h
 let K:=|-log (r 0)|+1
 have Kp:0<K:=by dsimp [K];positivity
 have S0:Tendsto (fun s=>S s 0) atTop (𝓝 (-log (r 0))):=((Real.continuousAt_log first.ne').tendsto.comp (R 0)).neg
 have cap:∀ᶠs in atTop,G s≤K:=by
   have large: -log (r 0)<K:=by dsimp [K];linarith [le_abs_self (-log (r 0))]
   filter_upwards [cofinal.eventually (doubled_test ht nt g hp),S0.eventually_lt_const large] with s T C
   exact (T (k s)).1.trans C.le
 have obs:∀ᶠs in atTop,∀j:ℕ,0≤S s j ∧ S s j≤16*(15:ℝ)^j*K:=by
   filter_upwards [cofinal.eventually (tower_budget ht nt g hp),cap] with s Q B;intro j
   have E:=Q (k s) j;exact ⟨E.1,E.2.trans (mul_le_mul_of_nonneg_left B (by positivity))⟩
 have rp(j):0<r j:=by
   apply lt_of_lt_of_le (Real.exp_pos (-(16*(15:ℝ)^j*K)))
   apply ge_of_tendsto (R j);filter_upwards [obs,cofinal.eventually (reference_range ht nt g hp)] with s E p
   let a:=tower (k s) j;have le:a≤side a 1:=by unfold side;omega
   have B:0<sample s j:=(p a _ _ _ _ le le le le).1
   apply (Real.le_log_iff_exp_le B).mp
   change -(_*_*_)≤log (sample s j);have e: -log (sample s j)≤16*(15:ℝ)^j*K:=(E j).2
   linarith only [e]
 let vals:=fun s (j:ℕ)=>S s j/(16:ℝ)^(j+1)
 have terms(j):Tendsto (fun s=>vals s j) atTop (𝓝 (-log (r j)/(16:ℝ)^(j+1))):=
   (((Real.continuousAt_log (rp j).ne').tendsto.comp (R j)).neg).div_const _
 have dom:∀ᶠs in atTop,∀j:ℕ,‖vals s j‖≤(15/16:ℝ)^j*K:=by
   filter_upwards [obs] with s E;intro j
   have p:0≤vals s j:=div_nonneg (E j).1 (by positivity)
   rw [Real.norm_eq_abs,abs_of_nonneg p]
   apply (div_le_iff₀ (by positivity : (0:ℝ)<16^(j+1))).mpr
   calc S s j≤16*(15:ℝ)^j*K:=(E j).2
        _=(15/16:ℝ)^j*K*16^(j+1):=by rw [div_pow,pow_succ];field_simp <;> ring
 have sm:Summable (fun j:ℕ=>(15/16:ℝ)^j*K):=(summable_geometric_of_lt_one
      (by norm_num:0≤(15/16:ℝ)) (by norm_num : (15/16:ℝ)<1)).mul_right K
 have H:=tendsto_tsum_of_dominated_convergence sm terms dom
 refine ⟨rp,H.congr' ?_⟩
 filter_upwards [cofinal.eventually (positive_series ht nt g hp)] with s P
 exact (P (k s)).tsum_eq
#print axioms tower_budget
#print axioms sparse_anchor
end LQG.Continuum.HanCubeReadout
