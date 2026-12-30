import LQG.Phenomenology.SolvableClockWDWBallisticReadout
import Mathlib.MeasureTheory.Function.Floor

/-! # Locating a detector with fixed physical log-volume resolution
Invert the exact lattice L_n=log(4(n+1)) rather than first rounding the
clock. Beyond its first point the selected cell is the unique half-open
interval [L_n,L_{n+1}). Its width vanishes along either moving front. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def atCell(y:ℝ):ℕ:=⌊exp y/4⌋₊-1
theorem cellIndex_meas:Measurable atCell:=by unfold atCell;fun_prop

theorem atCell_iff {n:ℕ}{y:ℝ}(h:Real.log 4≤y):
    atCell y=n ↔ centerTime n≤y ∧ y<centerTime (n+1):=by
  have z:1≤Real.exp y/4:=by
    have t:=Real.exp_le_exp.mpr h;rw [Real.exp_log (by norm_num)] at t;linarith
  have e:0<⌊Real.exp y/4⌋₊:=Nat.floor_pos.mpr z
  have a:0<4*count n:=by positivity [count_pos n]
  have b:0<4*count (n+1):=by positivity [count_pos (n+1)]
  change ⌊Real.exp y/4⌋₊-1=n ↔ Real.log (4*count n)≤y ∧ y<Real.log (4*count (n+1))
  rw [show (⌊Real.exp y/4⌋₊-1=n)↔⌊Real.exp y/4⌋₊=n+1 by omega,Nat.floor_eq_iff (by positivity),Real.log_le_iff_le_exp a,Real.lt_log_iff_exp_lt b,count_succ]
  unfold count;push_cast;constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem index_escapes:Tendsto atCell atTop atTop:=(tendsto_sub_atTop_nat 1).comp
    (tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.atTop_div_const (by norm_num:0<(4:ℝ))))

theorem endpoint_error:Tendsto (fun y=>y-centerTime (atCell y)) atTop (𝓝 0):=by
  apply squeeze_zero' _ _ (gap_zero.comp index_escapes)
  · filter_upwards [eventually_ge_atTop (Real.log 4)] with y hy
    exact sub_nonneg.mpr ((atCell_iff hy).mp rfl).1
  · filter_upwards [eventually_ge_atTop (Real.log 4)] with y hy
    change y-centerTime _≤centerTime _-centerTime _
    linarith only [((atCell_iff hy).mp rfl).2]

def resolvedDensity(f:ℝ→ℂ)(s x:ℝ):ℝ:=
  if Real.log 4≤x then cellBorn f s (atCell x) else 0

theorem readout_meas (f:ℝ→ℂ)(s:ℝ):Measurable (resolvedDensity f s):=by
  unfold resolvedDensity
  exact Measurable.ite measurableSet_Ici ((measurable_of_countable (cellBorn f s)).comp cellIndex_meas) measurable_const

theorem density_front {f:ℝ→ℂ}(F:ResolvedInput f)(x:ℝ):
    Tendsto (fun τ:ℝ=>resolvedDensity f τ (x+τ)) atTop (𝓝 (‖waveEnvelope (backwardData f) (-x)‖^2)) ∧
    Tendsto (fun τ:ℝ=>resolvedDensity f (-τ) (x+τ)) atTop (𝓝 (‖waveEnvelope (forwardData f) x‖^2)):=by
  let n:=fun τ:ℝ=>atCell (x+τ)
  let X:=fun τ:ℝ=>centerTime (n τ)-τ
  have t:Tendsto (fun τ:ℝ=>x+τ) atTop atTop:=tendsto_atTop_add_const_left atTop x tendsto_id
  have nT:Tendsto n atTop atTop:=index_escapes.comp t
  have xT:Tendsto X atTop (𝓝 x):=by
    have q:=tendsto_const_nhds (x:=x) |>.sub (endpoint_error.comp t)
    rw [sub_zero] at q;apply q.congr;intro u;dsimp [X,n];ring
  have R:=born_density_rays nT xT F
  constructor
  · apply R.1.congr';filter_upwards [t.eventually_ge_atTop (Real.log 4)] with τ hτ
    rw [resolvedDensity,if_pos hτ];dsimp [X,n];rw [sub_sub_cancel]
  · apply R.2.congr';filter_upwards [t.eventually_ge_atTop (Real.log 4)] with τ hτ
    rw [resolvedDensity,if_pos hτ];dsimp [X,n];congr 1;ring

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.density_front
