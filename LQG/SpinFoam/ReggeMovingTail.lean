import LQG.SpinFoam.ReggeDampedSymbol
import LQG.SpinFoam.DyadicTailControl
import LQG.SpinFoam.AngularHessianBlock

/-! O(R^-2) control of the ENTIRE unregulated intermediate region of
one true Lorentzian saddle, also uniformly for the Abel windows. It
refers to the fixed local physical chart cutoff, not the global ends of
SL₂(C)^4. It is stronger than suppression of any fixed exterior annulus. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Set Metric MeasureTheory KernelIBP
open scoped ContDiff Topology
noncomputable section
variable (S:CriticalConfiguration)
attribute [local irreducible] relative action dampKernel
theorem intermediate(p:Face→ℝ)(st:StationaryData p S.D)(cov:RapidityCover S.D.frame)(B:CoreCut LieDomain):
    ∃d:ℝ,0<d ∧ ∀A:LieDomain→ℂ,ContDiff ℝ ∞ A→HasCompactSupport A→tsupport A⊆closedBall 0 d→
    ∃C:ℝ,0≤C ∧ ∀s∈Icc 0 d,∀m:ℕ,(0 < m)→∀R:ℝ,0<R→
    ‖(m:ℂ)^22*(moment volume (fun x=>S.dampKernel p (s,x)) A m -
      B.core volume (fun x=>S.dampKernel p (s,x)) A m (zoom m*R))‖≤C/R^2:=by
  letI:=productVolume_haar
  obtain ⟨d,dp,hold⟩:=S.true_two_scale_annulus p st cov B.shell B.shell_smooth B.shell_compact B.shell_away
  refine ⟨d,dp,?_⟩;intro A a ac sub;obtain ⟨C,c0,H⟩:=hold 23 A a
  refine ⟨2*C,by positivity,?_⟩;intro s hs m hm R rp
  let f:=fun x=>S.dampKernel p (s,x)
  have fc:Continuous f:=(S.dampKernel_smooth p).continuous.comp (continuous_const.prodMk continuous_id)
  apply B.outside_core volume fc a.continuous ac sub c0 m hm R rp
  intro r hr
  by_cases rd:r≤d
  · rw [B.normalize_outer volume f A m r hr block_dimensions.2.2];exact H s hs r ⟨hr,rd⟩ m
  · rw [B.outer_empty volume f m d r dp (lt_of_not_ge rd) sub];simpa using c0
#print axioms intermediate
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
