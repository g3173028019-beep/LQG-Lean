import LQG.SpinFoam.CompleteAngularPropagatorDecay
/-! Uniform noncompact angular ellipticity while the principal-series label
moves over any compact real interval. In particular the instantaneous
frequency γ(j+η/m) stays in one family. The two angular symbols retain
rank even on collapsed boost limits; no rescaling of the group is used. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved.MovingLabel
open Complex Matrix Set Metric
open scoped ContDiff ComplexConjugate
noncomputable section
abbrev PV:=ℝ×V
lemma jointJ(n:ℕ)(ξ χ w:Spinor):ContDiff ℝ ∞ (fun q:PV=>J n q.1 ξ χ w q.2):=by
  have ea(q:PV):J n q.1 ξ χ w q.2=J n 0 ξ χ w q.2+(q.1:ℂ)*(J n 1 ξ χ w q.2-J n 0 ξ χ w q.2):=by
    simp only [J,symbol,cleared,ofReal_one,ofReal_zero];ring
  simp_rw [ea];exact ((smoothJ n 0 ξ χ w).comp contDiff_snd).add ((smLift contDiff_fst).mul (((smoothJ n 1 ξ χ w).comp contDiff_snd).sub ((smoothJ n 0 ξ χ w).comp contDiff_snd)))
lemma jointEll(k n:ℕ)(ξ χ w:Spinor):ContDiff ℝ ∞ (fun q:PV=>ell k n q.1 ξ χ w q.2):=
  (((damp_smooth k ξ χ).comp contDiff_snd).add (normSqS.comp (jointJ n ξ χ w))).add (normSqS.comp (jointJ n ξ χ (scale I w)))
lemma family_inverse(k n:ℕ){ξ χ:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq χ=1)(w:Spinor){ε:ℝ}(ep:0<ε){K:Set ℝ}(kc:IsCompact K):
    ∃R:PV→ℝ,ContDiff ℝ ∞ R ∧ ∀p∈K,∀x∈paramSet w ξ χ ε,R (p,x)*ell k (n+1) p ξ χ w x=1:=by
  obtain ⟨r,s,eq⟩:=smooth_inv_on (jointEll k (n+1) ξ χ w) (kc.prod (compact_param w ξ χ ε)) (fun q h=>by
    obtain ⟨_,⟨tr,a,b⟩,⟨m,z⟩,gap⟩:=h.2
    exact ell_pos k n q.1 ux uy ⟨fun e=>by rw [e,norm_zero] at tr;linarith,a,b,m,z⟩ (ep.trans_le gap))
  exact ⟨r,s,fun _ p _ x=>eq _ ⟨p,x⟩⟩
lemma jointU(n:ℕ)(ξ χ w:Spinor){R:PV→ℝ}(sr:ContDiff ℝ ∞ R):ContDiff ℝ ∞ (fun q:PV=>symU n q.1 ξ χ w (fun x=>R (q.1,x)) q.2):=
  (((smoothQ ξ χ).comp contDiff_snd).mul (smConj (jointJ n ξ χ w))).mul (smLift sr)
lemma jointA(n:ℕ)(ξ χ w:Spinor){R:PV→ℝ}(sr:ContDiff ℝ ∞ R):ContDiff ℝ ∞ (fun q:PV=>symA n q.1 ξ χ w (fun x=>R (q.1,x)) q.2):=(normSqS.comp (jointJ n ξ χ w)).mul sr
lemma slice{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{F:PV→E}(sf:ContDiff ℝ ∞ F)(p:ℝ):ContDiff ℝ ∞ (fun x:V=>F (p,x)):=sf.comp (contDiff_const.prodMk contDiff_id)
#print axioms family_inverse
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved.MovingLabel
