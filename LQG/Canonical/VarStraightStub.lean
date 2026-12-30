import LQG.Canonical.VarTetra
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Semialgebraic finite-Cʳ bending profiles with exact straight stubs.
A C∞ flat bump is not invoked as a semianalytic edge. At arbitrary
specified finite differentiability r the piecewise polynomial positive
part to power r+1 has the required derivatives through its junction. -/
namespace LQG.Canonical.VarTetra.Stub
open Filter Topology
open scoped ContDiff
noncomputable section
def pp (n:ℕ) (x:ℝ):ℝ:=(max x 0)^n
theorem pp_cont (n:ℕ):Continuous (pp n):=by unfold pp;fun_prop
theorem pp_recursive (n:ℕ) (x:ℝ):pp (n+2) x=x*pp (n+1) x:=by
  by_cases h:0≤x
  · simp [pp,max_eq_left h,pow_succ,mul_comm]
  · simp [pp,max_eq_right (le_of_not_ge h)]
theorem pp_deriv (n:ℕ) (x:ℝ):
    HasDerivAt (pp (n+2)) ((n+2:ℕ)*pp (n+1) x) x:=by
  rcases lt_trichotomy x 0 with h|h|h
  · have eq:pp (n+2)=ᶠ[𝓝 x] fun _=>0:=by
      filter_upwards [Iio_mem_nhds h] with y hy;simp [pp,max_eq_right (le_of_lt (show y<0 from hy))]
    simpa [pp,max_eq_right h.le] using (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq eq
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have l: Tendsto (pp (n+1)) (𝓝[≠] 0) (𝓝 0):=by
      simpa [pp] using ((pp_cont (n+1)).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    simp only [pp_recursive,zero_add,zero_mul,sub_zero]
    simp [pp] at l ⊢
    apply l.congr';filter_upwards [self_mem_nhdsWithin] with t ht
    have hn:t≠0:=ht;simp [hn,pp]
  · have eq:pp (n+2)=ᶠ[𝓝 x] fun y=>y^(n+2):=by
      filter_upwards [Ioi_mem_nhds h] with y hy;simp [pp,max_eq_left (le_of_lt (show 0<y from hy))]
    simpa [pp,max_eq_left h.le] using (hasDerivAt_pow (n+2) x).congr_of_eventuallyEq eq
theorem pp_smooth (r:ℕ):ContDiff ℝ r (pp (r+1)):=by
  induction r with
  | zero=>simpa using pp_cont 1
  | succ n ih=>
    change ContDiff ℝ ((n:ℕ∞ω)+1) (pp (n+2))
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun x=>(pp_deriv n x).differentiableAt,by simp,?_⟩
    rw [show deriv (pp (n+2))=(fun x=>(n+2:ℕ)*pp (n+1) x) from funext (fun x=>(pp_deriv n x).deriv)]
    exact contDiff_const.mul ih

def bend (r:ℕ) (t:ℝ):ℝ:=pp (r+1) (2*t-1)
theorem bent_smooth (r:ℕ):ContDiff ℝ r (bend r):=(pp_smooth r).comp (by fun_prop)
theorem straight {t:ℝ} (ht:t≤1/2) (r:ℕ):bend r t=0:=by
  simp [bend,pp,max_eq_right (by linarith:2*t-1≤0)]
theorem terminal (r:ℕ):bend r 1=1:=by norm_num [bend,pp]
theorem bounds (r:ℕ) {t:ℝ} (ht:0≤t) (hT:t≤1):0≤bend r t ∧ bend r t≤t:=by
  let b:=max (2*t-1) 0
  have hb:0≤b:=le_max_right _ _
  have hu:b≤t:=max_le (by linarith) ht
  change 0≤b^(r+1) ∧ b^(r+1)≤t
  refine ⟨pow_nonneg hb _,?_⟩
  calc
    b^(r+1)=b^r*b:=pow_succ _ _
    _≤1*b:=mul_le_mul_of_nonneg_right (pow_le_one₀ hb (hu.trans hT)) hb
    _=b:=one_mul _
    _≤t:=hu
#print axioms pp_smooth
#print axioms bent_smooth
end
end LQG.Canonical.VarTetra.Stub
