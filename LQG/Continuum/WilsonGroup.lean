import LQG.Continuum.DoubleWilson
/-! Link dressed multipliers to N actual integrations over matrices, with
the microscopic Wilson insertion repeated at every one-face gluing. -/
noncomputable section
open MeasureTheory Filter Real Polynomial
open scoped Topology
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph Angular CenterResidue HanFace

def dressedStep (l:ℝ) (m:ℕ) (w:ℝ[X]) (f:SU2→ℝ) (a:SU2) :=
    response l m (fun u=>w.eval (su2HalfTr u)*f (a*u)) /
    response l m (fun u=>w.eval (su2HalfTr u))
def dressedSteps (l:ℝ) (m:ℕ) (w:ℝ[X]) (f:SU2→ℝ) : ℕ→SU2→ℝ
 | 0=>f
 | N+1=>dressedStep l m w (dressedSteps l m w f N)

theorem average_central_product (w:ℝ[X]) (f:SU2→ℝ) (g:SU2) :
    classAverage (fun u=>w.eval (su2HalfTr u)*f u) g=w.eval (su2HalfTr g)*classAverage f g := by
  unfold classAverage
  simp_rw [su2HalfTr_conj]
  exact integral_const_mul (μ:=H) _ _

theorem dressed_step_matrix (l:ℝ) (m n:ℕ) (w:ℝ[X]) (a:SU2) (i j:Spin.I n) (p:ℂ→L[ℝ]ℝ) :
    dressedStep l m w (fun u=>p (Spin.D n u i j)) a=rawDressed l m w n*p (Spin.D n a i j) := by
  let f:=fun u:SU2=>p (Spin.D n (a*u) i j)
  let c:=p (Spin.D n a i j)
  let z:=fun u:SU2=>w.eval (su2HalfTr u)*f u
  have hc:Continuous f:=p.continuous.comp (((Spin.Dc n).matrix_elem i j).comp (continuous_const.mul continuous_id))
  have hz:Continuous z:=(w.continuous.comp continuous_su2HalfTr).mul hc
  have ec (g:SU2) : classAverage z g=(w*charPoly n).eval (su2HalfTr g)*c := by
    rw [show classAverage z g=w.eval (su2HalfTr g)*classAverage f g from average_central_product w f g,
      show classAverage f g=(charPoly n).eval (su2HalfTr g)*c from matrix_probe_average n a g i j p,eval_mul]
    ring
  have h : response l m z=c*classMean l (w*charPoly n).eval m := by
    rw [←response_classAverage l m hz,funext ec]
    have ei (g:SU2) : height l m (su2HalfTr g)*((w*charPoly n).eval (su2HalfTr g)*c)=
        c*(height l m (su2HalfTr g)*(w*charPoly n).eval (su2HalfTr g)) := by ring
    unfold response;simp_rw [ei];rw [integral_const_mul]
    have hr:=radial_response l m (f:=fun x=>(w*charPoly n).eval x) (w*charPoly n).continuous
    unfold response at hr;rw [hr]
  change response l m z/response l m (fun u=>w.eval (su2HalfTr u))=rawDressed l m w n*c
  rw [h,radial_response l m w.continuous];unfold rawDressed;ring

theorem dressed_step_scalar (l c:ℝ) (m:ℕ) (w:ℝ[X]) (f:SU2→ℝ) (a:SU2) :
    dressedStep l m w (fun u=>c*f u) a=c*dressedStep l m w f a := by
  unfold dressedStep response
  have e (g:SU2) : height l m (su2HalfTr g) * (w.eval (su2HalfTr g)*(c*f (a*g)))=
      c*(height l m (su2HalfTr g)*(w.eval (su2HalfTr g)*f (a*g))) := by ring
  simp_rw [e];rw [integral_const_mul];ring

theorem dressed_spectrum (l:ℝ) (m n N:ℕ) (w:ℝ[X]) (a:SU2) (i j:Spin.I n) (p:ℂ→L[ℝ]ℝ) :
    dressedSteps l m w (fun u=>p (Spin.D n u i j)) N a=rawDressed l m w n^N*p (Spin.D n a i j) := by
  induction N generalizing a with
  | zero=>simp [dressedSteps]
  | succ N ih=>
      change dressedStep l m w (dressedSteps l m w (fun u=>p (Spin.D n u i j)) N) a=_
      rw [funext ih,dressed_step_scalar,dressed_step_matrix,pow_succ];ring

theorem untuned_double_wilson_group_heat {t:ℝ} (ht:t∈band) (k:ℕ) {s:ℝ} (hs:0 ≤ s)
    (a:SU2) (i j:Spin.I k) (p:ℂ→L[ℝ]ℝ) :
    Tendsto (fun m:ℕ=>dressedSteps (t^3/4) m (wilsonProbe^2) (fun u=>p (Spin.D k u i j)) ⌊s*(m:ℝ)⌋₊ a)
      atTop (𝓝 (exp (-s*((cas k:ℝ)/2))*p (Spin.D k a i j))) := by
  simpa only [dressed_spectrum] using (double_wilson_heat ht k hs).mul_const (p (Spin.D k a i j))
#print axioms dressed_spectrum
#print axioms untuned_double_wilson_group_heat
end LQG.Continuum.MatrixClass
