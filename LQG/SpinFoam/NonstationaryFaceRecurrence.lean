import LQG.SpinFoam.PhysicalOneFaceIBP
import LQG.SpinFoam.TwoChartFrameRotation

/-! Exact affine CP¹ integral recurrence in the two independent real
directions. A nonmatching physical edge has either an angular
derivative or attenuation, with a single regular scalar parametrix.
No globally nonvanishing coordinate derivative is presumed. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Metric Set GroupHessian KernelIBP
open scoped ContDiff
noncomputable section
def dark(k:ℕ)(ξ χ:Spinor)(R:V→ℝ)(F:V→ℂ)(x:V):ℂ:=((damp k ξ χ x*R x:ℝ):ℂ)*F x
def transStep(n:ℕ)(p:ℝ)(ξ χ:Spinor)(R:V→ℝ): (V→ℂ)→V→ℂ:=
  totalAdj (up 1) (up I) (symU n p ξ χ (up 1) R) (symU n p ξ χ (up I) R)
theorem up_i:scale I (up 1)=up I:=by simp [up,scale]
theorem prod_window(c:V→ℂ){F:V→ℂ}(wf:window F):window (fun x=>c x*F x):=by
  apply window_of_vanish;intro x out;rw [window_zero wf out,mul_zero]
theorem sum_window{F G:V→ℂ}(f:window F)(g:window G):window (fun x=>F x+G x):=by
  apply window_of_vanish;intro x out;rw [window_zero f out,window_zero g out,add_zero]
theorem chart_eligible(X Y:Frame){ξ χ:Spinor}{ε:ℝ}(mis:ε≤columnMis X Y ξ χ){u:ℂ}(small:‖u‖≤2):
    Aparam X Y u∈paramSet (up 1) ξ χ ε:=by
  apply make_param X Y (chart_ne _)
  · change max ‖(1:ℂ)‖ ‖u‖≤2;rw [max_le_iff,norm_one];exact ⟨by norm_num,small⟩
  · simp [chart,up,areaDet]
  · exact mis
theorem phase_split(k n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor){ε:ℝ}(mis:ε≤columnMis X Y ξ (antipode η)){R:V→ℝ}
    (inv:∀x∈paramSet (up 1) ξ (antipode η) ε,R x*ell k (n+1) p ξ (antipode η) (up 1) x=1)
    {F:V→ℂ}(wf:window F)(u:ℂ):
    let x:=Aparam X Y u;let χ:=antipode η
    F x=dark k ξ χ R F x+(part (n+1) p ξ χ (up 1) R F x+part (n+1) p ξ χ (up I) R F x):=by
  intro x χ
  by_cases sm:‖u‖≤2
  · have e:=inv x (chart_eligible X Y mis sm)
    unfold ell at e;rw [up_i] at e
    unfold dark part symA
    have ec:=congrArg Complex.ofReal e
    simp only [ofReal_one,ofReal_mul,ofReal_add] at ec ⊢
    linear_combination -(F x)*ec
  · have z:F x=0:=window_zero wf (chart_out X Y (lt_of_not_ge sm))
    simp [dark,part,z]
theorem face_recur(k n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor){ε:ℝ}(mis:ε≤columnMis X Y ξ (antipode η)){R:V→ℝ}
    (sr:ContDiff ℝ ∞ R)(inv:∀x∈paramSet (up 1) ξ (antipode η) ε,R x*ell k (n+1) p ξ (antipode η) (up 1) x=1)
    {F:V→ℂ}(sf:ContDiff ℝ ∞ F)(wf:window F)(m:ℕ):
    ((m+1:ℕ):ℂ)*(obs (n+1) p X Y ξ η (m+1) F-obs (n+1) p X Y ξ η (m+1) (dark k ξ (antipode η) R F))=
        -obs (n+1) p X Y ξ η (m+1) (transStep (n+1) p ξ (antipode η) R F):=by
  let χ:=antipode η
  let a(v:ℂ):=part (n+1) p ξ χ (up v) R F
  let b(v:ℂ):=adjoint (up v) (symU (n+1) p ξ χ (up v) R) F
  let d:=dark k ξ χ R F
  let O:=obs (n+1) p X Y ξ η (m+1)
  have sa(v:ℂ):ContDiff ℝ ∞ (a v):=(smLift (smoothA _ _ _ _ _ sr)).mul sf
  have wa(v:ℂ):window (a v):=prod_window _ wf
  have sb(v:ℂ):ContDiff ℝ ∞ (b v):=smoothAdj _ (smoothU _ _ _ _ _ sr) sf
  have wb(v:ℂ):window (b v):=adjoint_window _ _ wf
  have sd:ContDiff ℝ ∞ d:=(smLift ((damp_smooth k ξ χ).mul sr)).mul sf
  have wd:window d:=prod_window _ wf
  have add(F G:V→ℂ)(fs:ContDiff ℝ ∞ F)(fw:window F)(gs:ContDiff ℝ ∞ G)(gw:window G):O (fun x=>F x+G x)=O F+O G:=obs_add (n+1) p X Y ξ η (m+1) fs fw gs gw
  have S:O F=O d+(O (a 1)+O (a I)):=by
    rw [←add _ _ (sa 1) (wa 1) (sa I) (wa I),←add _ _ sd wd ((sa 1).add (sa I)) (sum_window (wa 1) (wa I))]
    apply integral_congr_ae;apply ae_of_all;intro u
    change _*(↑(rho (Aparam X Y u))*F (Aparam X Y u))= _*(↑(rho (Aparam X Y u))*_)
    rw [phase_split k n p X Y ξ η mis inv wf u]
  have B:O (transStep (n+1) p ξ χ R F)=O (b 1)+O (b I):=add _ _ (sb 1) (wb 1) (sb I) (wb I)
  have h(v:ℂ):((m+1:ℕ):ℂ)*O (a v)= -O (b v):=component_ibp n p X Y ξ η sr sf wf v m
  change ((m+1:ℕ):ℂ)*(O F-O d)= -O (transStep (n+1) p ξ χ R F)
  rw [S,B];linear_combination h 1+h I
#print axioms face_recur
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
