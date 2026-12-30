import LQG.Canonical.LorentzSpatialBracket

/-! Restrict a four-dimensional Lorentz connection to a fixed time slice.
Derivatives of the restricted 3d fields are genuine directional derivatives
of the original spacetime connection; no matching jets are postulated. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

def slice (t : ℝ) (x : V3) : V := ![t,x 0,x 1,x 2]
def fieldSlice (L : End→L[ℝ]V3) (W : Conn) (t : ℝ) : Form1 :=
  fun a x=>L (W a.succ (slice t x))
def extrinsicSlice := fieldSlice boostCLM
def intrinsicSlice := fieldSlice spinCLM

theorem slice_diff (t : ℝ) : Differentiable ℝ (slice t) := by
  apply differentiable_pi.mpr
  intro i; fin_cases i
  · exact differentiable_const _
  · exact differentiable_apply (0 : Fin 3)
  · exact differentiable_apply (1 : Fin 3)
  · exact differentiable_apply (2 : Fin 3)

theorem full_slice_diff (L : End→L[ℝ]V3) (W : Conn) (t : ℝ) (x : V3) (a : Fin 3)
    (hw : ∀ b,DifferentiableAt ℝ (W b) (slice t x)) : DifferentiableAt ℝ (fieldSlice L W t a) x :=
  L.differentiableAt.comp x ((hw _).comp x (slice_diff t x))

theorem slice_line (t s : ℝ) (x : V3) (a : Fin 3) :
    slice t (coordLine x a s)=line (slice t x) a.succ s := by
  funext j; fin_cases a <;> fin_cases j <;> norm_num [slice,coordLine,line,dir,Pi.single_apply]

theorem field_jet (L : End→L[ℝ]V3) (W : Conn) (t : ℝ) (x : V3) (a b : Fin 3)
    (hw : DifferentiableAt ℝ (W b.succ) (slice t x)) :
    HasDerivAt (fun s=>fieldSlice L W t b (coordLine x a s)) (L (pD a.succ (W b.succ) (slice t x))) 0 := by
  have d : HasDerivAt (fun s=>W b.succ (line (slice t x) a.succ s)) (pD a.succ (W b.succ) (slice t x)) 0 :=
    (hw.lineDifferentiableAt (v:=dir a.succ)).hasDerivAt.congr_deriv hw.lineDeriv_eq_fderiv
  have g:=L.hasFDerivAt.comp_hasDerivAt 0 d
  simpa only [fieldSlice,slice_line,Function.comp_def] using g

theorem slice_regular (L : End→L[ℝ]V3) (W : Conn) (t : ℝ) (x : V3) (hw : ∀ b,DifferentiableAt ℝ (W b) (slice t x)) :
    ChartRegular (fieldSlice L W t) x :=
  fun a b i=>(hasDerivAt_pi.mp (field_jet L W t x a b (hw _)) i).differentiableAt

theorem slice_partial (L : End→L[ℝ]V3) (W : Conn) (t : ℝ) (x : V3) (a b : Fin 3)
    (hw : ∀ b,DifferentiableAt ℝ (W b) (slice t x)) :
    dCoord (fieldSlice L W t b) x a=L (pD a.succ (W b.succ) (slice t x)) :=
  funext fun i=>(hasDerivAt_pi.mp (field_jet L W t x a b (hw _)) i).deriv

theorem space_curvature (W : Conn) (t : ℝ) (x : V3) (a b : Fin 3)
    (hw : ∀ b,DifferentiableAt ℝ (W b) (slice t x)) (hs : MetricConnectionAt W (slice t x)) :
    pack (curv W a.succ b.succ (slice t x)) =
    (covCurl (intrinsicSlice W t) (extrinsicSlice W t) x a b,
     curvature (intrinsicSlice W t) x a b-extrinsicSlice W t a x ⨯₃ extrinsicSlice W t b x) := by
  rw [packed_curvature W _ _ _ hs]
  apply Prod.ext
  · simp only [covCurl,covDerivative,extrinsicSlice,slice_partial _ W t x _ _ hw]
    change boostCLM (pD a.succ (W b.succ) (slice t x)) - boostCLM (pD b.succ (W a.succ) (slice t x)) + (spinCLM (W a.succ (slice t x)) ⨯₃ boostCLM (W b.succ (slice t x))+
        boostCLM (W a.succ (slice t x)) ⨯₃ spinCLM (W b.succ (slice t x))) =
        boostCLM (pD a.succ (W b.succ) (slice t x))+spinCLM (W a.succ (slice t x)) ⨯₃ boostCLM (W b.succ (slice t x))-
       (boostCLM (pD b.succ (W a.succ) (slice t x))+spinCLM (W b.succ (slice t x)) ⨯₃ boostCLM (W a.succ (slice t x)))
    rw [show boostCLM (W a.succ (slice t x)) ⨯₃ spinCLM (W b.succ (slice t x))=
        -(spinCLM (W b.succ (slice t x)) ⨯₃ boostCLM (W a.succ (slice t x))) from (cross_anticomm _ _).symm]
    abel
  · simp only [curvature,intrinsicSlice,slice_partial _ W t x _ _ hw]
    change spinCLM (pD a.succ (W b.succ) (slice t x))-spinCLM (pD b.succ (W a.succ) (slice t x))+(_-_) = _+_-_
    abel

#print axioms space_curvature
end
end LQG.Canonical.Cartan4
