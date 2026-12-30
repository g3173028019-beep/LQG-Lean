import LQG.Canonical.MatrixTransportJet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! For any C² complex 2×2 matrix field, the opposite ordered mixed partials
of the actual entries agree. Unitarity gives an explicit adjoint for the
smooth inverse needed in comparing two transports around a rectangle. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph Matrix
noncomputable section
abbrev Plane := ℝ × ℝ
abbrev MField := Plane → M2

def SmoothM (F : MField) := ∀ i j, ContDiff ℝ 2 (fun p => F p i j)
def mx (F : MField) (p : Plane) : M2 := fun i j => deriv (fun t => F (t,p.2) i j) p.1
def my (F : MField) (p : Plane) : M2 := fun i j => deriv (fun t => F (p.1,t) i j) p.2

theorem smooth_mul {F G : MField} (hf : SmoothM F) (hg : SmoothM G) :
    SmoothM (fun p => F p * G p) := by
  intro i j; simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hf i 0).mul (hg 0 j)).add ((hf i 1).mul (hg 1 j))

theorem smooth_comp {F : MField} (hf : SmoothM F) {p : Plane→Plane} (hp : ContDiff ℝ 2 p) :
    SmoothM (F ∘ p) := fun i j => (hf i j).comp hp

theorem smooth_inverse (U : Plane→SU2) (hu : SmoothM (fun p=>(U p).val)) :
    SmoothM (fun p => ((U p)⁻¹).val) := by
  intro i j
  exact (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp (hu j i)

theorem xSlice {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : Plane→T} {p : Plane} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (t,p.2)) (fderiv ℝ f p (1,0)) p.1 := by
  exact hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

theorem ySlice {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : Plane→T} {p : Plane} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (p.1,t)) (fderiv ℝ f p (0,1)) p.2 := by
  exact hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

theorem jet_x {F : MField} (hf : SmoothM F) (p : Plane) :
    jet (fun t => F (t,p.2)) (mx F p) p.1 :=
  fun i j => (xSlice (((hf i j).differentiable (by norm_num)) p)).differentiableAt.hasDerivAt

theorem jet_y {F : MField} (hf : SmoothM F) (p : Plane) :
    jet (fun t => F (p.1,t)) (my F p) p.2 :=
  fun i j => (ySlice (((hf i j).differentiable (by norm_num)) p)).differentiableAt.hasDerivAt

theorem smooth_mixed (F : MField) (hF : SmoothM F) (p : Plane) :
    jet (fun s => my F (s,p.2)) (my (mx F) p) p.1 := by
  intro i j
  let f : Plane→ℂ := fun u => F u i j
  have hf : ContDiff ℝ 2 f := hF i j
  have h1 := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  have ev (v : Plane) : Differentiable ℝ (fun u => fderiv ℝ f u v) :=
    h2.clm_apply (differentiable_const v)
  have H (v w : Plane) :
      fderiv ℝ (fun u => fderiv ℝ f u v) p w = fderiv ℝ (fderiv ℝ f) p w v := by
    rw [fderiv_clm_apply (h2 p) (differentiableAt_const v)]; simp
  have hxy := xSlice (ev (0,1) p)
  have hyx := (ySlice (ev (1,0) p)).deriv
  rw [H] at hxy hyx
  have eq := hf.contDiffAt.isSymmSndFDerivAt (x:=p) (by simp) (1,0) (0,1)
  rw [eq, ←hyx] at hxy
  change HasDerivAt (fun s => deriv (fun t=> f (s,t)) p.2)
    (deriv (fun t => deriv (fun s => f (s,t)) p.1) p.2) p.1
  have y (s : ℝ) := (ySlice (h1 (s,p.2))).deriv
  have x (t : ℝ) := (xSlice (h1 (p.1,t))).deriv
  simp only at x y
  simpa only [x,y] using hxy

#print axioms smooth_inverse
#print axioms smooth_mixed
end
end LQG.Canonical.Plaquette
