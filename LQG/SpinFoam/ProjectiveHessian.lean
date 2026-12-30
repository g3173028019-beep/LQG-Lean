import LQG.SpinFoam.ChartQuadraticDrop

/-! Genuine second derivative of the real part of the Lorentzian coherent
wedge action. The curvature is isotropic in a complex chart and strictly
negative in every nonzero complex direction at any saturated positive-spin
wedge. This is its projective block, not the full group-spinor Hessian. -/
namespace LQG.SpinFoam
open Complex Filter
open scoped Topology
noncomputable section

private def dropLog (d:ℝ→ℝ) (s:ℝ) := Real.log (1-s^2*d s)
private def dropSlope (d:ℝ→ℝ) (s:ℝ) := -(2*s*d s+s^2*deriv d s)/(1-s^2*d s)
private theorem nonzero_near {d:ℝ→ℝ} (hd:ContDiff ℝ 2 d) :
    ∀ᶠ s:ℝ in 𝓝 0, 1-s^2*d s≠0 := by
  have hc:Continuous (fun s:ℝ=>1-s^2*d s):=continuous_const.sub ((continuous_id.pow 2).mul hd.continuous)
  exact hc.continuousAt.eventually_ne (by norm_num : 1-(0:ℝ)^2*d 0≠0)
private theorem drop_first {d:ℝ→ℝ} (hd:ContDiff ℝ 2 d) (s:ℝ) (hs:1-s^2*d s≠0) :
    HasDerivAt (dropLog d) (dropSlope d s) s := by
  have H:=(hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_pow 2 s).mul ((hd.differentiable (by decide) s).hasDerivAt))
  apply (H.log hs).congr_deriv
  dsimp [dropSlope]; ring
private theorem drop_second {d:ℝ→ℝ} (hd:ContDiff ℝ 2 d) :
    HasDerivAt (deriv (dropLog d)) (-2*d 0) 0 := by
  have idd:=hasDerivAt_id' (0:ℝ)
  have p:=hasDerivAt_pow 2 (0:ℝ)
  have h0:=(hd.differentiable (by decide) (0:ℝ)).hasDerivAt
  have h1:=(hd.differentiable_deriv_two (0:ℝ)).hasDerivAt
  have num:=((((idd.const_mul 2).mul h0).add (p.mul h1))).neg
  have den:=(hasDerivAt_const 0 (1:ℝ)).sub (p.mul h0)
  have H:HasDerivAt (dropSlope d) (-2*d 0) 0 := by
    apply (num.div den (by norm_num)).congr_deriv
    simp
  apply H.congr_of_eventuallyEq
  filter_upwards [nonzero_near hd] with s hs
  exact (drop_first hd s hs).deriv

/-- n=2j. Phase-branch independent real part j log R of the actual spin
exponent; the nonexponential CP¹ density is not part of this action. -/
def chartRealAction (n:ℕ) (X Y:Frame) (u v:ℂ) (ξ η:Spinor) (s:ℝ) :=
  (n:ℝ)/2*Real.log (lorentzRatio X Y (affineRay u v s) ξ η)

def chartStiffness (n:ℕ) (X Y:Frame) (u:ℂ) := (n:ℝ)*
  ((sizeSq (transport X (1,u)))⁻¹^2+(sizeSq (transport Y (1,u)))⁻¹^2)

theorem actual_chart_hessian (n:ℕ) (X Y:Frame) (u v:ℂ) {ξ η:Spinor}
    (hξ:sizeSq ξ=1) (hη:sizeSq η=1) (hs:lorentzRatio X Y (1,u) ξ η=1) :
    HasDerivAt (deriv (chartRealAction n X Y u v ξ η))
      (-chartStiffness n X Y u*normSq v) 0 := by
  obtain ⟨hx,hy⟩:=(saturated_iff_aligned X Y (by simp : (1,u)≠((0,0):Spinor)) hξ hη).mp hs
  let dx:=chartDrop X u v
  let dy:=chartDrop Y u v
  have sx:ContDiff ℝ 2 dx:=chartDrop_smooth ..
  have sy:ContDiff ℝ 2 dy:=chartDrop_smooth ..
  let c:ℝ:=(n:ℝ)/2
  have eq1 : chartRealAction n X Y u v ξ η =ᶠ[𝓝 0] (fun s=>c*(dropLog dx s+dropLog dy s)) := by
    filter_upwards [nonzero_near sx,nonzero_near sy] with s Hx Hy
    simp only [chartRealAction,lorentzRatio,wedgeRatio,actual_projection_quadratic X u v hξ hx,
      actual_projection_quadratic Y u v ((sizeSq_antipode η).trans hη) hy]
    rw [Real.log_mul Hx Hy];rfl
  have eq2 : deriv (fun s=>c*(dropLog dx s+dropLog dy s)) =ᶠ[𝓝 0]
      (fun s=>c*(deriv (dropLog dx) s+deriv (dropLog dy) s)) := by
    filter_upwards [nonzero_near sx,nonzero_near sy] with s Hx Hy
    have H:=(drop_first sx s Hx).add (drop_first sy s Hy)
    rw [(drop_first sx s Hx).deriv,(drop_first sy s Hy).deriv]
    exact (H.const_mul c).deriv
  apply (((drop_second sx).add (drop_second sy)).const_mul c).congr_of_eventuallyEq (eq1.deriv.trans eq2) |>.congr_deriv
  simp [c,dx,dy,chartDrop,chartStiffness,chartSize,div_eq_mul_inv];ring

theorem chart_stiffness_pos {n:ℕ} (hn:0<n) (X Y:Frame) (u:ℂ) :
    0<chartStiffness n X Y u := by
  have Xpos:=sizeSq_pos (transport_ne_zero X (by simp : (1,u)≠((0,0):Spinor)))
  have Ypos:=sizeSq_pos (transport_ne_zero Y (by simp : (1,u)≠((0,0):Spinor)))
  unfold chartStiffness;positivity

#print axioms actual_chart_hessian
#print axioms chart_stiffness_pos
end
end LQG.SpinFoam
