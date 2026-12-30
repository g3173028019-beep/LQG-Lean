import LQG.SpinFoam.PhysicalDampedMomentBound

/-! Uniform rapid nonstationary decay of a genuine EPRL propagator in
a compact affine chart window relative to the exact Haar-integrable
two-end angular mass. The external frames need not stay in any bounded
set and the coefficient does not depend on them. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Set Finset Metric KernelIBP
open scoped ContDiff
noncomputable section
theorem chart_decay(k n:ℕ)(p:ℝ){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1){ε:ℝ}(ep:0<ε)
    {b:ℂ→ℝ}(sb:ContDiff ℝ ∞ b)(wc:tsupport b⊆closedBall 0 2):
    ∃C:ℝ,0≤C ∧ ∀X Y:Frame,ε≤columnMis X Y ξ (antipode η)→∀m:ℕ,
      ((m+1:ℕ):ℝ)^k*‖obs (n+1) p X Y ξ η (m+1) (liftWindow b)‖≤C*(∫u,denP X Y u):=by
  let χ:=antipode η
  have uc:sizeSq χ=1:=(sizeSq_antipode η).trans uy
  obtain ⟨R,sr,inv⟩:=physical_parametrix k n p ux uc (up 1) ep
  let T:=transStep (n+1) p ξ χ R
  let A(j:ℕ):V→ℂ:=T^[j] (liftWindow b)
  have aw(j:ℕ):ContDiff ℝ ∞ (A j) ∧ window (A j):=iter_windows (up 1) (up I) (smoothU (n+1) p ξ χ (up 1) sr)
    (smoothU (n+1) p ξ χ (up I) sr) (lift_window sb wc).1 (lift_window sb wc).2 j
  choose c cp estimate using fun j=>bounded_moments k n p ux uy ε sr (aw j).1 (aw j).2
  let B:=∑j∈range (k+1),c j
  have bp:0≤B:=sum_nonneg (fun j _=>cp j)
  have maxb(j:ℕ)(hj:j≤k):c j≤B:=single_le_sum (fun i _=>cp i) (mem_range.mpr (by omega))
  refine ⟨((k+1:ℕ):ℝ)*B,mul_nonneg (by positivity) bp,?_⟩
  intro X Y mis m
  let L:=∫u,denP X Y u
  have lp:0≤L:=integral_nonneg (fun u=>(denP_pos X Y u).le)
  let O:=obs (n+1) p X Y ξ η (m+1)
  let I(j:ℕ):ℂ:=O (A j)
  let D(j:ℕ):ℂ:=O (dark k ξ χ R (A j))
  have recurrence (j : ℕ) (_hj : j < k) : ((m+1:ℕ):ℂ)*(I j-D j) = -(I (j+1)) := by
    have h:=face_recur k n p X Y ξ η mis sr inv (aw j).1 (aw j).2 m
    have e:A (j+1)=T (A j):=Function.iterate_succ_apply' T _ _
    change ((m+1:ℕ):ℂ)*(O (A j)-O (dark k ξ χ R (A j)))= -O (A (j+1))
    rw [e];exact h
  have rem(j:ℕ)(hj:j<k):((m+1:ℕ):ℝ)^k*‖D j‖≤B*L:=
    ((estimate j X Y mis m).2).trans (mul_le_mul_of_nonneg_right (maxb _ hj.le) lp)
  have last:‖I k‖≤B*L:=((estimate k X Y mis m).1).trans (mul_le_mul_of_nonneg_right (maxb _ le_rfl) lp)
  have H:=finite_damped_recursion k m I D (B*L) (mul_nonneg bp lp) recurrence rem last
  change ((m+1:ℕ):ℝ)^k*‖I 0‖≤(((k+1:ℕ):ℝ)*B)*L
  rw [mul_assoc];exact H
#print axioms chart_decay
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
