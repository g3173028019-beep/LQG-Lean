import LQG.SpinFoam.MovingLabelBounds
/-! Oscillatory CP¹ propagator estimate uniform over compact families of
principal labels and the complete noncompact Lorentz frame space. Local
parametrices, adjoints and moment bounds here are genuinely joint in p. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved.MovingLabel
open MeasureTheory Complex Set Finset Metric KernelIBP
open scoped ContDiff
noncomputable section
lemma family_chart(k n:ℕ){K:Set ℝ}(kc:IsCompact K){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1){ε:ℝ}(ep:0<ε)
    {b:ℂ→ℝ}(sb:ContDiff ℝ ∞ b)(wc:tsupport b⊆closedBall 0 2):
    ∃C:ℝ,0≤C ∧ ∀p∈K,∀X Y:Frame,ε≤columnMis X Y ξ (antipode η)→∀m:ℕ,
      ((m+1:ℕ):ℝ)^k*‖obs (n+1) p X Y ξ η (m+1) (liftWindow b)‖≤C*(∫u,denP X Y u):=by
  let χ:=antipode η
  have uc:sizeSq χ=1:=(sizeSq_antipode η).trans uy
  obtain ⟨R,sr,inv⟩:=family_inverse k n ux uc (up 1) ep kc
  let T:=jointStep (n+1) ξ χ R
  let W:PV→ℂ:=fun x=>liftWindow b x.2
  let A(j:ℕ):PV→ℂ:=T^[j] W
  have aw(j:ℕ):ContDiff ℝ ∞ (A j) ∧ ∀p:ℝ,window (fun x=>A j (p,x)):=iterate_family (n+1) ξ χ sr ((lift_window sb wc).1.comp contDiff_snd) (fun _=>(lift_window sb wc).2) j
  choose c cp estimate using fun j=>moving_moments k n kc ux uy ε sr (aw j).1 (aw j).2
  let B:=∑j∈range (k+1),c j
  have bp:0≤B:=sum_nonneg (fun j _=>cp j)
  have maxb(j:ℕ)(hj:j≤k):c j≤B:=single_le_sum (fun i _=>cp i) (mem_range.mpr (by omega))
  refine ⟨((k+1:ℕ):ℝ)*B,mul_nonneg (by positivity) bp,?_⟩;intro p pk X Y mis m
  let L:=∫u,denP X Y u
  have lp:0≤L:=integral_nonneg (fun u=>(denP_pos X Y u).le)
  let O:=obs (n+1) p X Y ξ η (m+1)
  let I(j:ℕ):ℂ:=O (fun x=>A j (p,x))
  let D(j:ℕ):ℂ:=O (dark k ξ χ (fun x=>R (p,x)) (fun x=>A j (p,x)))
  have recurrence(j:ℕ)(_hj:j<k):((m+1:ℕ):ℂ)*(I j-D j)= -(I (j+1)):=by
    have h:=face_recur k n p X Y ξ η mis (slice sr p) (inv p pk) (slice (aw j).1 p) ((aw j).2 p) m
    have aa(x:V):A (j+1) (p,x)=transStep (n+1) p ξ χ (fun y=>R (p,y)) (fun y=>A j (p,y)) x:=by
      rw [show A (j+1)=T (A j) from Function.iterate_succ_apply' T _ _];exact step_slice _ _ _ sr (aw j).1 p x
    change _= -O (fun x=>A (j+1) (p,x));simp_rw [aa];exact h
  have rem(j:ℕ)(hj:j<k):((m+1:ℕ):ℝ)^k*‖D j‖≤B*L:=((estimate j p pk X Y mis m).2).trans (mul_le_mul_of_nonneg_right (maxb _ hj.le) lp)
  have last:‖I k‖≤B*L:=((estimate k p pk X Y mis m).1).trans (mul_le_mul_of_nonneg_right (maxb _ le_rfl) lp)
  have final:=finite_damped_recursion k m I D (B*L) (mul_nonneg bp lp) recurrence rem last
  change ((m+1:ℕ):ℝ)^k*‖I 0‖≤(((k+1:ℕ):ℝ)*B)*L;rw [mul_assoc];exact final
#print axioms family_chart
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved.MovingLabel
