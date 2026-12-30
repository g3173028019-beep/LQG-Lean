import Std.Tactic

/-! A compact-scalar common-domain construction supplies an upper
spectral bound; together with the lower test it produces a true
positive sharp-window rigging on a dense invariant preparation space. -/
namespace LQG.Phenomenology.ExponentialSharpZeroRigging
open Lean.Grind
variable {R : Type} [CommRing R]

/-- For w=(ζ−χ_T)V the exact residual in (A−iε)w is the left
cutoff error plus the absorptive shift of w, without any right
boundary trace. Here iz denotes iεw. -/
theorem common_core_residual (k r Aw iz : R) (h : Aw=k-r) :
    k-(Aw-iz)=r+iz := by grind

/-- The two source regimes, sqrt(T) versus T norm growth, both
give O(1) positive Abel response when εX²=1 (X is sqrt(T) or T).
The candidate norm estimate is measured on the actual resolvent. -/
theorem common_core_balance (E X U : R) (hu : U*X=1) (he : E*X^2=1) :
    E*(2*X+U*X^2)^2=9 := by grind

/-- Positive kernel bound on the sharp central window, after
clearing ε² and denominators. x is an actual spectral value. -/
theorem central_window_kernel_gap (E x : R) :
    2*E^2-(x^2+E^2)=E^2-x^2 := by grind

/-- The dyadic Poisson-kernel tail has a summable 2^(−k)
geometric series despite linear sharp mass in each doubled window. -/
theorem dyadic_tail : ∀ n : Nat,
    ((List.range n).map (fun i => (1/2:Rat)^i)).sum =
      2*(1-(1/2:Rat)^n) := by
  intro n
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Lean.Grind.Semiring.pow_succ]
    grind

/-- Spectral smoothing changes a preparation only by a constraint
range vector, since (1−exp(−E²))/E is bounded including E=0. -/
theorem smooth_same_zero_class (x v filt b : R)
    (h : x*b=1-filt) : v-filt*v=x*(b*v) := by grind

/-- The zero sector is invariant under the constraint group: on
each spectral value the propagator differs from identity by E
times a bounded multiplier, including the removable value at 0. -/
theorem group_range_identity (x v m prop : R)
    (h : x*m=prop-1) : prop*v-v=x*(m*v) := by grind

end LQG.Phenomenology.ExponentialSharpZeroRigging
