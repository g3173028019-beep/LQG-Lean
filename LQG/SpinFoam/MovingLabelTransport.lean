import LQG.SpinFoam.MovingLabelEllipticity
/-! All orders of the physical two-direction weighted angular adjoint
lift smoothly over p. Differentiation takes place in CP¹, not in p;
the zero frequency component of the lifted velocity is essential. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved.MovingLabel
open Complex Matrix Metric Set Filter
open scoped ContDiff
noncomputable section
def jointAdj(w:Spinor)(U F:PV→ℂ)(q:PV):ℂ:=fderiv ℝ (fun y=>U y*F y) q (0,step w q.2)+(divW w q.2:ℂ)*(U q*F q)
lemma adj_smooth(w:Spinor){U F:PV→ℂ}(u:ContDiff ℝ ∞ U)(f:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (jointAdj w U F):=
  (((u.mul f).fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const.prodMk ((smoothStep w).comp contDiff_snd))).add ((smLift ((smoothDiv w).comp contDiff_snd)).mul (u.mul f))
lemma adj_slice(w:Spinor){U F:PV→ℂ}(u:ContDiff ℝ ∞ U)(f:ContDiff ℝ ∞ F)(p:ℝ)(x:V):
    jointAdj w U F (p,x)=adjoint w (fun y=>U (p,y)) (fun y=>F (p,y)) x:=by
  let W:=fun q:PV=>U q*F q
  let B:=fun v:V=>(p,v)
  have wb:HasFDerivAt W (fderiv ℝ W (B x)) (B x):=((u.mul f).differentiable (by simp) _).hasFDerivAt
  have b:HasFDerivAt B ((0:V→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ V)) x:=(hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  have h: fderiv ℝ (W ∘ B) x=(fderiv ℝ W (B x)).comp ((0:V→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ V)):=(wb.comp x b).fderiv
  change _=fderiv ℝ (W ∘ B) x (step w x)+_;rw [h];rfl
abbrev familyU(n:ℕ)(ξ χ w:Spinor)(R:PV→ℝ)(q:PV):ℂ:=symU n q.1 ξ χ w (fun x=>R (q.1,x)) q.2
def jointStep(n:ℕ)(ξ χ:Spinor)(R:PV→ℝ)(F:PV→ℂ)(q:PV):ℂ:=jointAdj (up 1) (familyU n ξ χ (up 1) R) F q+jointAdj (up I) (familyU n ξ χ (up I) R) F q
lemma step_smooth(n:ℕ)(ξ χ:Spinor){R:PV→ℝ}{F:PV→ℂ}(sr:ContDiff ℝ ∞ R)(sf:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (jointStep n ξ χ R F):=(adj_smooth _ (jointU n ξ χ _ sr) sf).add (adj_smooth _ (jointU n ξ χ _ sr) sf)
lemma step_slice(n:ℕ)(ξ χ:Spinor){R:PV→ℝ}{F:PV→ℂ}(sr:ContDiff ℝ ∞ R)(sf:ContDiff ℝ ∞ F)(p:ℝ)(x:V):
    jointStep n ξ χ R F (p,x)=transStep n p ξ χ (fun y=>R (p,y)) (fun y=>F (p,y)) x:=by
  rw [jointStep,adj_slice _ (jointU _ _ _ _ sr) sf,adj_slice _ (jointU _ _ _ _ sr) sf];rfl
lemma iterate_family(n:ℕ)(ξ χ:Spinor){R:PV→ℝ}{F:PV→ℂ}(sr:ContDiff ℝ ∞ R)(sf:ContDiff ℝ ∞ F)(wf:∀p:ℝ,window (fun x=>F (p,x)))(j:ℕ):
    ContDiff ℝ ∞ ((jointStep n ξ χ R)^[j] F) ∧ ∀p:ℝ,window (fun x=>((jointStep n ξ χ R)^[j] F) (p,x)):=by
  induction j with
  | zero=>exact ⟨sf,wf⟩
  | succ j ih=>
    rw [Function.iterate_succ_apply'];refine ⟨step_smooth _ _ _ sr ih.1,?_⟩;intro p
    simp_rw [step_slice n ξ χ sr ih.1 p];exact sum_window (adjoint_window _ _ (ih.2 p)) (adjoint_window _ _ (ih.2 p))
#print axioms iterate_family
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved.MovingLabel
