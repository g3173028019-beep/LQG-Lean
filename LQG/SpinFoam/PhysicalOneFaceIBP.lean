import LQG.SpinFoam.WeightedChartTransfer
import LQG.SpinFoam.AngularWindowSupport

/-! One directional identity at the level of the physical face
integral, with the unbounded positive angular measure retained. A
direction can vanish: no division by an individual symbol occurs. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Metric Set KernelIBP
open scoped ContDiff
noncomputable section
theorem chart_out(X Y:Frame){u:ℂ}(far:2<‖u‖):Aparam X Y u∉strip:=by change ¬ ‖u‖≤2;exact far.not_ge
theorem disk_compact {f:ℂ→ℂ}(out:∀u,2<‖u‖→f u=0):HasCompactSupport f:=by
  apply (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset (isClosed_tsupport _)
  apply isClosed_closedBall.closure_subset_iff.mpr
  intro u hu;by_contra no
  exact hu (out u (by simpa [Metric.mem_closedBall,not_le] using no))
theorem compact_flow(X Y:Frame)(U:V→ℂ){F:V→ℂ}(wf:window F):HasCompactSupport (flow X Y U F):=by
  apply disk_compact;intro u hu;rw [flow,current,window_zero wf (chart_out X Y hu)];ring
theorem compact_amplitude(X Y:Frame){F:V→ℂ}(wf:window F):HasCompactSupport (amplitude X Y F):=by
  apply disk_compact;intro u hu;rw [amplitude,window_zero wf (chart_out X Y hu),mul_zero]
def obs(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor)(m:ℕ)(F:V→ℂ):ℂ:=moment volume (Kchart n p X Y ξ η) (amplitude X Y F) m
theorem obs_add(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor)(m:ℕ){F G:V→ℂ}
    (sf:ContDiff ℝ ∞ F)(wf:window F)(sg:ContDiff ℝ ∞ G)(wg:window G):
    obs n p X Y ξ η m (fun x=>F x+G x)=obs n p X Y ξ η m F+obs n p X Y ξ η m G:=by
  have it{H:V→ℂ}(s:ContDiff ℝ ∞ H)(w:window H):Integrable (fun u=>Kchart n p X Y ξ η u^m*amplitude X Y H u):=
    (((k_smooth ..).continuous.pow m).mul (amplitude_smooth X Y s).continuous).integrable_of_hasCompactSupport ((compact_amplitude X Y w).mul_left)
  unfold obs moment
  rw [←integral_add (it sf wf) (it sg wg)];apply integral_congr_ae;apply ae_of_all;intro u;unfold amplitude;ring
def part(n:ℕ)(p:ℝ)(ξ χ w:Spinor)(R:V→ℝ)(F:V→ℂ)(x:V):ℂ:=(symA n p ξ χ w R x:ℂ)*F x
theorem current_algebra{r:ℝ}(nz:r≠0){U d A K:ℂ}(h:(r:ℂ)*U*d=A*K)(F:ℂ):
    (↑r⁻¹:ℂ)*(U*F)*d=(↑(r⁻¹^2):ℂ)*(A*F)*K:=by
  push_cast;field_simp [ofReal_ne_zero.mpr nz];linear_combination F*h
theorem component_ibp(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor){R:V→ℝ}(sr:ContDiff ℝ ∞ R){F:V→ℂ}
    (sf:ContDiff ℝ ∞ F)(wf:window F)(v:ℂ)(m:ℕ):
    ((m+1:ℕ):ℂ)*obs (n+1) p X Y ξ η (m+1) (part (n+1) p ξ (antipode η) (up v) R F)=
      -obs (n+1) p X Y ξ η (m+1) (adjoint (up v) (symU (n+1) p ξ (antipode η) (up v) R) F):=by
  let U:=symU (n+1) p ξ (antipode η) (up v) R
  have su:=smoothU (n+1) p ξ (antipode η) (up v) sr
  let f:=Kchart (n+1) p X Y ξ η
  let A:=amplitude X Y (part (n+1) p ξ (antipode η) (up v) R F)
  let B:=amplitude X Y (adjoint (up v) U F)
  let W:=flow X Y U F
  have sym(u:ℂ):W u * dir f v u = A u*f u:=by
    let x:=Aparam X Y u
    have h:=true_current n p X Y ξ η R u v
    dsimp only at h
    rw [←ofReal_mul] at h
    let c:ℂ:=(symA (n+1) p ξ (antipode η) (up v) R x:ℂ)
    change (↑(radius x):ℂ)*U x*dir f v u=c*f u at h
    change (↑((radius x)⁻¹):ℂ)*(U x*F x)*dir f v u=(↑((radius x)⁻¹^2):ℂ)*(c*F x)*f u
    exact current_algebra (radiusP X Y u).ne' h (F x)
  change ((m+1:ℕ):ℂ)*moment volume f A (m+1) = -moment volume f B (m+1)
  exact multiplicative_step volume (f:=f) (A:=A) (B:=B) (W:=W) (v:=v)
    (k_smooth (n+1) p X Y ξ η) (flow_smooth X Y su sf) (compact_flow X Y U wf) sym (fun u=>actual_div X Y su sf v u) m
#print axioms component_ibp
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
