import LQG.SpinFoam.ProjectiveHessian
import LQG.SpinFoam.CoherentVertex

/-! The full twenty-real-dimensional spinor block, with the four Lorentz
frames held fixed. Its real Hessian has no null direction for positive
spins. No Gaussian is substituted for the true amplitude. -/
namespace LQG.SpinFoam
open Complex Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section

def vertexChartAction (D:Boundary) (G:Fin 4→Frame) (u v:Face→ℂ) (s:ℝ) :=
  ∑ f, chartRealAction (D.twoSpin f) (fixLast G f.1.1) (fixLast G f.1.2) (u f) (v f) (D.source f) (D.sink f) s
def faceStiffness (D:Boundary) (G:Fin 4→Frame) (u:Face→ℂ) (f:Face) :=
  chartStiffness (D.twoSpin f) (fixLast G f.1.1) (fixLast G f.1.2) (u f)
def SpinorSaturation (D:Boundary) (G:Fin 4→Frame) (u:Face→ℂ) := ∀f,
  lorentzRatio (fixLast G f.1.1) (fixLast G f.1.2) (1,u f) (D.source f) (D.sink f)=1

private theorem chart_diff_near (n:ℕ) (X Y:Frame) (u v:ℂ) {ξ η:Spinor}
    (hξ:sizeSq ξ=1) (hη:sizeSq η=1) (hs:lorentzRatio X Y (1,u) ξ η=1) :
    ∀ᶠ s:ℝ in 𝓝 0, DifferentiableAt ℝ (chartRealAction n X Y u v ξ η) s := by
  obtain ⟨hx,hy⟩:=(saturated_iff_aligned X Y (by simp : (1,u)≠((0,0):Spinor)) hξ hη).mp hs
  let A(T:Frame)(s:ℝ):=1-s^2*chartDrop T u v s
  have hA (T:Frame) : ContDiff ℝ 2 (A T) := contDiff_const.sub ((contDiff_id.pow 2).mul (chartDrop_smooth ..))
  have neq(T:Frame) : ∀ᶠ s:ℝ in 𝓝 0,A T s≠0 := (hA T).continuous.continuousAt.eventually_ne (by simp [A])
  have heq : chartRealAction n X Y u v ξ η = fun s=>(n:ℝ)/2*Real.log (A X s*A Y s) := by
    funext s
    simp only [chartRealAction,lorentzRatio,wedgeRatio,actual_projection_quadratic X u v hξ hx,
      actual_projection_quadratic Y u v ((sizeSq_antipode η).trans hη) hy,A]
  rw [heq]
  filter_upwards [neq X,neq Y] with s Hx Hy
  exact ((((hA X).differentiable (by decide) s).mul ((hA Y).differentiable (by decide) s)).log
    (mul_ne_zero Hx Hy)).const_mul _

theorem vertex_projective_hessian (D:Boundary) (G:Fin 4→Frame) {u:Face→ℂ}
    (hs:SpinorSaturation D G u) (v:Face→ℂ) :
    HasDerivAt (deriv (vertexChartAction D G u v))
      (-(∑f,faceStiffness D G u f*normSq (v f))) 0 := by
  let F(f:Face):ℝ→ℝ:=chartRealAction (D.twoSpin f) (fixLast G f.1.1) (fixLast G f.1.2)
    (u f) (v f) (D.source f) (D.sink f)
  have heach(f:Face):∀ᶠ s:ℝ in 𝓝 0,DifferentiableAt ℝ (F f) s :=
    chart_diff_near _ _ _ _ _ (D.source_norm f) (D.sink_norm f) (hs f)
  have H : HasDerivAt (fun s=>∑f,deriv (F f) s) (∑ f,-(faceStiffness D G u f*normSq (v f))) 0 := by
    apply HasDerivAt.fun_sum;intro f _
    change HasDerivAt (deriv (chartRealAction _ _ _ _ _ _ _)) (-(chartStiffness _ _ _ _ * normSq (v f))) 0
    rw [←neg_mul]
    exact actual_chart_hessian (D.twoSpin f) (fixLast G f.1.1) (fixLast G f.1.2)
      (u f) (v f) (D.source_norm f) (D.sink_norm f) (hs f)
  rw [Finset.sum_neg_distrib] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [Filter.eventually_all.mpr heach] with s h
  exact (HasDerivAt.fun_sum (fun f (_:f∈(Finset.univ:Finset Face))=>(h f).hasDerivAt)).deriv

theorem positive_weighted {ι:Type*} [Fintype ι] (c:ι→ℝ) (hc:∀ i,0<c i) {w:ι→ℂ}
    (hw:w≠0) : 0<∑i,c i*normSq (w i) := by
  classical
  by_contra! h
  apply hw;funext i
  apply normSq_eq_zero.mp
  have nonneg(j:ι):0≤c j*normSq (w j):=mul_nonneg (hc j).le (normSq_nonneg _)
  have hi: c i*normSq (w i)≤∑j,c j*normSq (w j):=Finset.single_le_sum (fun j _=>nonneg j) (Finset.mem_univ i)
  exact (mul_eq_zero.mp (le_antisymm (hi.trans h) (nonneg i))).resolve_left (hc i).ne'

theorem face_stiffness_pos (D:Boundary) (G:Fin 4→Frame) (u:Face→ℂ) (f:Face) (hn:0<D.twoSpin f):
    0<faceStiffness D G u f :=
  chart_stiffness_pos hn (fixLast G f.1.1) (fixLast G f.1.2) (u f)

#print axioms vertex_projective_hessian
#print axioms positive_weighted
#print axioms face_stiffness_pos
end
end LQG.SpinFoam
