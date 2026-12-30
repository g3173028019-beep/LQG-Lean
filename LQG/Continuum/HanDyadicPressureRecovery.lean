import LQG.Continuum.HanAbsoluteFromShapes
import LQG.Continuum.ClockAdjacentScalePressure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
/-! Adjacent-box pressure tomography. The exact compensated free energy
is a *positive* series of measurable neighboring-box ratios. Its next
two-box measurement brackets the full unknown tail. -/
noncomputable section
open Real Filter Finset
open scoped Topology NNReal
namespace LQG.Continuum.HanCubeReadout
open HanBulk CenterResidue Pocket
theorem splitting {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k q:ℕ,
 cost k m q t g h=((q:ℝ)+1)^4*anchor k m t g h-anchor (side k q) m t g h:=by
 filter_upwards [compensated_even_floor ht nt g hp] with m floor;intro k q
 let a:=side k q
 have P:0<renBox a a a a m t g h:=zero_lt_one.trans_le (floor ..)
 have cnt:(vbox a a a a:ℝ)/(vbox k k k k:ℝ)=((q:ℝ)+1)^4:=by
   simp only [vbox,period,a,side];push_cast;field_simp <;> ring
 change -log (shapeRatio k a a a a m t g h)=_
 rw [split_reference,cnt,Real.log_mul (exp_pos _).ne' P.ne',Real.log_exp]
 change -(_+_)=((q:ℝ)+1)^4*log (renBox k k k k m t g h)-log (renBox a a a a m t g h)
 ring
theorem physical_surface_bound {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k q:ℕ,0<q→
 let G:=anchor k m t g h;let residual:=anchor (side k q) m t g h
 0≤residual ∧ residual≤(((q:ℝ)+1)^4-(q:ℝ)^4)*G ∧ residual≤4*((q:ℝ)+1)^3*G:=by
 filter_upwards [readout ht nt g hp,splitting ht nt g hp,compensated_even_floor ht nt g hp] with m cut S floor
 intro k q qp
 apply ClockPressureReadout.surface_order (Nat.cast_nonneg (α:=ℝ) q) (Real.log_nonneg (floor ..))
 · linarith only [S k q]
 · exact cut k q qp
def tower (k:ℕ):ℕ→ℕ|0=>k|n+1=>side (tower k n) 1
private theorem total_side (k n:ℕ):tower k n + 1 = (k+1)*2^n:=by
 induction n with
 | zero=>simp [tower]
 | succ n ih=>
   calc tower k (n+1)+1=(tower k n+1)*2:=by simp only [tower,side];ring
        _=_:=by rw [ih,pow_succ];ring
private theorem exact_dilation (k n:ℕ):tower k n=side k (2^n-1):=by
 have p:0<2^n:=by positivity
 have H:=total_side k n
 apply Nat.add_right_cancel (m:=1)
 calc tower k n+1=(k+1)*2^n:=H
      _=(k+1)*((2^n-1)+1):=by rw [Nat.sub_add_cancel p]
      _=side k (2^n-1)+1:=by unfold side;ring
def increments (k m:ℕ)(t g:ℝ)(h:ℝ≥0)(n:ℕ):ℝ:=cost (tower k n) m 1 t g h
def partial (k m:ℕ)(t g:ℝ)(h:ℝ≥0)(n:ℕ):ℝ:=
 ∑j∈range n,increments k m t g h j/(16:ℝ)^(j+1)
private theorem scale_sum (S:ℕ→ℝ)(n:ℕ):
 (∑j∈range n,S j/(16:ℝ)^(j+1))=ClockPressureReadout.dyadicSum S n/(16:ℝ)^n:=by
 induction n with
 | zero=>simp [ClockPressureReadout.dyadicSum]
 | succ n ih=>
   rw [Finset.sum_range_succ,ih,ClockPressureReadout.dyadicSum,pow_succ];field_simp <;> ring
/-- This checks the upper and lower numerical stopping criterion
without trusting a ratio test on the observed sequence. -/
theorem measured_remainder {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k n:ℕ,
 let err:=anchor k m t g h-partial k m t g h n
 let sn:=increments k m t g h n
 err=anchor (tower k n) m t g h/(16:ℝ)^n ∧
 sn/(16:ℝ)^(n+1)≤err ∧ err≤sn/(16:ℝ)^n:=by
 filter_upwards [splitting ht nt g hp,doubled_test ht nt g hp] with m split trap;intro k n
 let G:=fun j=>anchor (tower k j) m t g h
 let S:=increments k m t g h
 have balance(j):S j=16*G j-G (j+1):=by simpa [S,G,increments,tower] using split (tower k j) 1
 have B(j):G j≤S j ∧ S j≤16*G j:=trap (tower k j)
 have F:=ClockPressureReadout.measured_tail G S balance B n
 have p:0<(16:ℝ)^n:=by positivity
 have E:anchor k m t g h-partial k m t g h n=G n/(16:ℝ)^n:=by
   change anchor k m t g h-(∑j∈range n,S j/(16:ℝ)^(j+1))=G n/(16:ℝ)^n
   rw [scale_sum]
   calc _=((16:ℝ)^n*G 0-ClockPressureReadout.dyadicSum S n)/(16:ℝ)^n:=by
            change G 0-_/((16:ℝ)^n)=_
            field_simp [p.ne'] <;> ring
        _= _:=by rw [F.1]
 refine ⟨E,?_⟩;change S n/(16:ℝ)^(n+1)≤_ ∧ _≤S n/(16:ℝ)^n
 rw [E,pow_succ]
 constructor
 · apply (div_le_div_iff₀ (by positivity) p).mpr;nlinarith only [mul_le_mul_of_nonneg_right (B n).2 p.le]
 · exact div_le_div_of_nonneg_right (B n).1 p.le
/-- Convergent sum of pressure-free, directly adjacent size ratios
for the genuine thermodynamically subtracted Han reference box. -/
theorem positive_series {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k:ℕ,
 HasSum (fun j=>increments k m t g h j/(16:ℝ)^(j+1)) (anchor k m t g h):=by
 filter_upwards [measured_remainder ht nt g hp,doubled_test ht nt g hp,
  physical_surface_bound ht nt g hp,compensated_even_floor ht nt g hp] with m rem trap surf floor
 intro k;let G:=anchor k m t g h
 have g0:0≤G:=Real.log_nonneg (floor ..)
 have s0(j):0≤increments k m t g h j:=(Real.log_nonneg (floor ..)).trans (trap (tower k j)).1
 apply (hasSum_iff_tendsto_nat_of_nonneg (fun j=>div_nonneg (s0 j) (by positivity)) _).mpr
 have tiny:Tendsto (fun n:ℕ=>4*G/(2:ℝ)^n) atTop (𝓝 0):=
   tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
 apply Metric.tendsto_atTop.mpr;intro ε ep
 obtain ⟨N,hN⟩:=eventually_atTop.mp (tiny.eventually_lt_const ep)
 refine ⟨max N 1,?_⟩;intro n hn
 have n1:0<n:=lt_of_lt_of_le (by decide:0<1) ((le_max_right ..).trans hn)
 have p:1<(2:ℕ)^n:=one_lt_pow₀ (by decide:1<(2:ℕ)) n1.ne'
 have C:((2^n-1:ℕ):ℝ)+1=(2:ℝ)^n:=by exact_mod_cast Nat.sub_add_cancel p.le
 have flag:0<2^n-1:=by omega
 have B:=surf k (2^n-1) flag
 have err:= (rem k n).1;rw [exact_dilation] at err
 have v:(16:ℝ)^n=((2:ℝ)^n)^4:=by rw [←pow_mul,mul_comm,pow_mul];norm_num
 have E:0≤G-partial k m t g h n:=by rw [err];exact div_nonneg B.1 (by positivity)
 have bound:G-partial k m t g h n≤4*G/(2:ℝ)^n:=by
   rw [err,v];have h:=B.2.2;rw [C] at h
   apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
   nlinarith only [mul_le_mul_of_nonneg_right h (by positivity:0≤(2:ℝ)^n)]
 change dist (partial k m t g h n) G<ε
 rw [Real.dist_eq,abs_of_nonpos (by linarith only [E])]
 linarith only [bound,hN n ((le_max_left ..).trans hn)]
#print axioms physical_surface_bound
#print axioms measured_remainder
#print axioms positive_series
end LQG.Continuum.HanCubeReadout
