import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
/-! Positivity of arbitrary shifted clock-moment matrices and its stability
under a moving spectrum, dimension, lattice spacing and growing clock indices.
Used for the physical pressure-subtracted Han spin-foam box. -/
noncomputable section
open Filter Finset Real
open scoped Topology
namespace LQG.Continuum.ClockMoments
variable {ι : Type*} [Fintype ι]
def powerSum (w:ι→ℝ)(n:ℕ):ℝ:=∑i,w i^n

/-- For N>=1 this is the exact finite thermal Gram form, including
multiplicities and zero eigenmodes. Nonnegative *squared* transfer values
suffice; the single-time transfer need not be positive. -/
theorem thermal_gram (w:ι→ℝ){κ:Type*}[Fintype κ](x:κ→ℝ)(n:κ→ℕ)(q:ℕ):
 (∑i,∑j,x i*x j*powerSum w (q+n i+n j))=
 ∑s,w s^q*(∑i,x i*w s^(n i))^2:=by
  classical
  simp only [powerSum,mul_sum]
  rw [sum_comm]
  simp only [sq,sum_mul,mul_sum,pow_add]
  conv_lhs => enter [2,j];rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl;intro s _
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

theorem thermal_gram_pos (w:ι→ℝ)(pos:∀i,0 ≤ w i){κ:Type*}[Fintype κ]
 (x:κ→ℝ)(n:κ→ℕ)(q:ℕ):
 0 ≤ ∑i,∑j,x i*x j*powerSum w (q+n i+n j):=by
  rw [thermal_gram]
  exact sum_nonneg fun s _=>mul_nonneg (pow_nonneg (pos s) _) (sq_nonneg _)

/-- Positive Hankel forms pass to every physical-clock subsequence,
without a common Hilbert space or time-independent finite rank. -/
theorem limiting_gram {κ:Type*}[Fintype κ](K:ℕ→κ→κ→ℝ)(G:κ→κ→ℝ)
 (pos:∀ᶠm:ℕ in atTop,∀x:κ→ℝ,0 ≤ ∑i,∑j,x i*x j*K m i j)
 (limits:∀i j,Tendsto (fun m=>K m i j) atTop (𝓝 (G i j)))(x:κ→ℝ):
 0 ≤ ∑i,∑j,x i*x j*G i j:=by
  apply ge_of_tendsto _ (pos.mono fun _ H=>H x)
  exact tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun j _=>(limits i j).const_mul _

/-- Stieltjes log-convexity, including the case of equal moment ratios. -/
theorem two_clock_minor (w:ι→ℝ)(pos:∀i,0 ≤ w i)(q n k:ℕ):
 (powerSum w (q+n+k))^2 ≤ powerSum w (q+n+n)*powerSum w (q+k+k):=by
  let u:=fun i=>Real.sqrt (w i^q)*w i^n
  let v:=fun i=>Real.sqrt (w i^q)*w i^k
  have sqs(i:ι):Real.sqrt (w i^q)^2=w i^q:=Real.sq_sqrt (pow_nonneg (pos i) _)
  have H:=sum_mul_sq_le_sq_mul_sq (univ:Finset ι) u v
  have uv:(∑i,u i*v i)=powerSum w (q+n+k):=by
    apply sum_congr rfl;intro i _
    dsimp [u,v];rw [pow_add,pow_add]
    calc _ = Real.sqrt (w i^q)^2*(w i^n*w i^k):=by ring
         _ = _:=by rw [sqs i];ring
  have uu:(∑i,u i^2)=powerSum w (q+n+n):=by
    apply sum_congr rfl;intro i _
    dsimp [u];rw [mul_pow,sqs,pow_add,pow_add];ring
  have vv:(∑i,v i^2)=powerSum w (q+k+k):=by
    apply sum_congr rfl;intro i _
    dsimp [v];rw [mul_pow,sqs,pow_add,pow_add];ring
  simpa only [uv,uu,vv] using H
#print axioms thermal_gram_pos
#print axioms limiting_gram
#print axioms two_clock_minor
end LQG.Continuum.ClockMoments
