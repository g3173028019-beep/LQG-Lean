import LQG.Kinematics.ClosedCircleReparametrization
/-! Although the seam rotations depend on the random monodromy, its
Haar variable can first be held fixed. Arbitrary simultaneous per-point
left rotations then preserve the entire uncountable endpoint product.
After integration the joint measure is unchanged by every invertible
degree ±1 reparametrization, not merely its one-edge marginals. -/
noncomputable section
namespace LQG.Kinematics.Graph.ClosedCircle.Lift
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
set_option backward.isDefEq.respectTransparency false
variable (F : Lift)

theorem reindex_haar : MeasurePreserving (fun u : Phase → SU2 => fun q => u (F.phaseMap q))
    (Interval.framesLaw Phase) (Interval.framesLaw Phase) := by
  have h := (iIndepFun_infinitePi (P:=fun _ : Phase => H)
    (X:=fun _ (u:SU2)=>u) (fun _=>measurable_id)).precomp F.phaseMap.injective
  have ev (q:Phase) : HasLaw (fun u:Phase→SU2=>u (F.phaseMap q)) H (Interval.framesLaw Phase) :=
    (measurePreserving_eval_infinitePi (fun _ : Phase=>H) (F.phaseMap q)).hasLaw
  have m : Measurable (fun u : Phase→SU2 => fun q => u (F.phaseMap q)) :=
    measurable_pi_iff.mpr (fun q=>measurable_pi_apply _)
  exact ⟨m,(h.hasLaw_infinitePi ev m.aemeasurable).map_eq⟩

def rotate (M : SU2) (u : Phase→SU2) (q : Phase) : SU2 :=
  M ^ ⌊F.f q.val⌋ * u (F.phaseMap q)
theorem conditional (M : SU2) : MeasurePreserving (F.rotate M) (Interval.framesLaw Phase) (Interval.framesLaw Phase) := by
  let h (q : Phase) := M ^ (⌊F.f q.val⌋:ℤ)
  have p (q : Phase) := measurePreserving_mul_left H (h q)
  have lr : MeasurePreserving (fun u : Phase→SU2 => fun q => h q*u q)
      (Interval.framesLaw Phase) (Interval.framesLaw Phase) := by
    refine ⟨measurable_pi_iff.mpr (fun q => (p q).measurable.comp (measurable_pi_apply q)),?_⟩
    unfold Interval.framesLaw
    rw [infinitePi_map_pi (fun _:Phase=>H) (fun q=>(p q).measurable)]
    simp_rw [(p _).map_eq]
  exact lr.comp F.reindex_haar
theorem monodromy_haar : MeasurePreserving (fun M : SU2 => M^F.deg) H H := by
  rcases F.orientation with h|h
  · simpa only [h,zpow_one] using MeasurePreserving.id H
  · simpa only [h,zpow_neg_one] using reverse_haar
theorem pull_law : MeasurePreserving F.pull law law := by
  have mg : Measurable (Function.uncurry F.rotate) := by
    apply measurable_pi_iff.mpr
    intro q
    change Measurable (fun x : SU2 × (Phase→SU2) =>
      x.1 ^ (⌊F.f q.val⌋:ℤ) * x.2 (F.phaseMap q))
    fun_prop
  have r := F.monodromy_haar.skew_product (g:=F.rotate) mg
    (Filter.Eventually.of_forall (fun M=>(F.conditional M).map_eq))
  exact measurePreserving_swap.comp (r.comp measurePreserving_swap)
#print axioms pull_law
end LQG.Kinematics.Graph.ClosedCircle.Lift
