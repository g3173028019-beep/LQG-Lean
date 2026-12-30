import LQG.SpinFoam.UnregulatedKernelIBP

/-! An all-order, unregulated estimate. The amplitude can be complex and
need not shrink with m. N-fold integration by parts never enlarges its
support; the constants depend on actual derivatives on that patch, not m.
No assertion uniform up to a stationary point is made. -/
namespace LQG.SpinFoam.KernelIBP
open Set MeasureTheory Filter Function
open scoped Topology ContDiff
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable [MeasurableSpace E][BorelSpace E] (μ:Measure E)[μ.IsAddHaarMeasure]
theorem all_order_decay{f:E→ℂ}{v:E}(fs:ContDiff ℝ ∞ f)(bound:∀x,‖f x‖≤1)(N:ℕ)(A:E→ℂ)(a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(ok:∀x∈tsupport A,dir f v x≠0):
    ∃C:ℝ,0≤C ∧ ∀m:ℕ,(m:ℝ)^N*‖moment μ f A m‖≤C:=by
  induction N generalizing A with
  | zero =>
    refine ⟨∫x,‖A x‖ ∂μ,integral_nonneg (fun _=>norm_nonneg _),?_⟩
    intro m;simp only [pow_zero,one_mul]
    apply norm_integral_le_of_norm_le (a.continuous.integrable_of_hasCompactSupport ac).norm
    apply ae_of_all;intro x;rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg (f x)) (bound x)) (norm_nonneg (A x))).trans_eq (one_mul _)
  | succ N ih =>
    obtain ⟨bs,bc,supp⟩:=transferred fs a ac ok
    obtain ⟨c,c0,hc⟩:=ih (transfer f A v) bs bc (fun x hx=>ok x (supp hx))
    refine ⟨c,c0,?_⟩;intro m
    have e:=congrArg norm (kernel_ibp μ fs a ac ok m)
    rw [norm_mul,norm_natCast,norm_neg] at e
    have h:(m:ℝ) ≤ (m+1:ℕ):=by exact_mod_cast Nat.le_succ m
    rw [pow_succ,mul_assoc]
    calc (m:ℝ)^N*((m:ℝ)*‖moment μ f A m‖)≤((m+1:ℕ):ℝ)^N*(((m+1:ℕ):ℝ)*‖moment μ f A m‖):=by gcongr
         _=_:=by rw [e]
         _≤c:=hc (m+1)
#print axioms all_order_decay
end
end LQG.SpinFoam.KernelIBP
