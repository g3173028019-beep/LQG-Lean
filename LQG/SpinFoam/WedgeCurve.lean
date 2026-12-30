import LQG.SpinFoam.PhaseDifferential
import LQG.SpinFoam.NativeWaveCasimirs

/-! Relate the spinor-line differential to the first jets of actual group
orbits, without substituting an affine chord for a finite Lorentz boost. -/
namespace LQG.SpinFoam
open Complex
open scoped ComplexConjugate
noncomputable section

theorem native_wave_diff (n : ℕ) (p : ℝ) (xi : Spinor) {a : Spinor} (ha : a≠(0,0)) :
    DifferentiableAt ℝ (cohWave n p xi) a := by
  let flip (z : Spinor) : LightlikePort.C2 := ![z.2,z.1]
  have hf : DifferentiableAt ℝ flip a := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact differentiableAt_snd
    · exact differentiableAt_fst
  have hn : flip a≠0 := by
    intro e; apply ha; exact Prod.ext (congrFun e 1) (congrFun e 0)
  exact ((oriented_wave_smooth n p xi (flip a) hn).differentiableAt (by decide)).comp a hf

theorem native_size_diff (a : Spinor) : DifferentiableAt ℝ sizeSq a := by
  let r := Complex.reCLM.differentiable
  let i := Complex.imCLM.differentiable
  have x : DifferentiableAt ℝ (fun z : Spinor => z.1.re) a := r.differentiableAt.comp a differentiableAt_fst
  have y : DifferentiableAt ℝ (fun z : Spinor => z.1.im) a := i.differentiableAt.comp a differentiableAt_fst
  have u : DifferentiableAt ℝ (fun z : Spinor => z.2.re) a := r.differentiableAt.comp a differentiableAt_snd
  have v : DifferentiableAt ℝ (fun z : Spinor => z.2.im) a := i.differentiableAt.comp a differentiableAt_snd
  exact ((x.mul x).add (y.mul y)).add ((u.mul u).add (v.mul v))

def pairKernel (n : ℕ) (p : ℝ) (xi eta : Spinor) (q : Spinor×Spinor) :=
  coherentKernel n p q.1 q.2 xi eta

theorem pairKernel_diff (n : ℕ) (p : ℝ) (xi eta : Spinor) {a b : Spinor}
    (ha : a≠(0,0)) (hb : b≠(0,0)) :
    DifferentiableAt ℝ (pairKernel n p xi eta) (a,b) := by
  let W₁ (q : Spinor×Spinor) := cohWave n p xi q.1
  let W₂ (q : Spinor×Spinor) := cohWave n p (antipode eta) q.2
  let AB (q : Spinor×Spinor) := sizeSq q.1*sizeSq q.2
  have d₁ : DifferentiableAt ℝ W₁ (a,b) := (native_wave_diff n p xi ha).comp (a,b) differentiableAt_fst
  have d₂ : DifferentiableAt ℝ W₂ (a,b) := (native_wave_diff n p _ hb).comp (a,b) differentiableAt_snd
  have dA : DifferentiableAt ℝ (fun q : Spinor×Spinor => sizeSq q.1) (a,b) :=
    DifferentiableAt.comp (g:=sizeSq) (f:=Prod.fst) (a,b) (native_size_diff a) differentiableAt_fst
  have dB : DifferentiableAt ℝ (fun q : Spinor×Spinor => sizeSq q.2) (a,b) :=
    DifferentiableAt.comp (g:=sizeSq) (f:=Prod.snd) (a,b) (native_size_diff b) differentiableAt_snd
  have dAB : DifferentiableAt ℝ AB (a,b) := dA.fun_mul dB
  have d := ((Complex.conjCLE.differentiableAt.comp (a,b) d₁).mul d₂).mul
    (Complex.ofRealCLM.differentiableAt.comp (a,b) dAB)
  apply d.congr_of_eventuallyEq
  have openA : IsOpen {q : Spinor×Spinor | q.1 ≠ (0,0)} := isOpen_ne_fun continuous_fst continuous_const
  have openB : IsOpen {q : Spinor×Spinor | q.2 ≠ (0,0)} := isOpen_ne_fun continuous_snd continuous_const
  filter_upwards [openA.mem_nhds ha,openB.mem_nhds hb] with q h1 h2
  have m : (↑(sizeSq q.1*sizeSq q.2):ℂ) ≠0 := by
    exact_mod_cast (mul_pos (sizeSq_pos h1) (sizeSq_pos h2)).ne'
  have eq := cohWave_product n p xi eta h1 h2
  exact (eq_div_iff m).mp eq |>.symm

theorem spinLine_hasDeriv (a w : Spinor) : HasDerivAt (spinLine a w) w 0 := by
  have e (c t : ℂ) : HasDerivAt (fun s : ℝ => c+(s:ℂ)*t) t 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const t).const_add c
  exact (e a.1 w.1).prodMk (e a.2 w.2)

theorem actual_wedge_orbit_deriv (n : ℕ) (p : ℝ) (xi eta : Spinor)
    {A B : ℝ→Spinor} {α β : Spinor} (hA : HasDerivAt A α 0) (hB : HasDerivAt B β 0)
    (ha : A 0≠(0,0)) (hb : B 0≠(0,0))
    (hx : ∃ c,xi=scale c (A 0)) (hy : ∃ c,antipode eta=scale c (B 0)) :
    HasDerivAt (fun s => coherentKernel (n+1) p (A s) (B s) xi eta)
      (coherentKernel (n+1) p (A 0) (B 0) xi eta *
        (I*(spinPhaseSlope (n+1) p (covSlope (B 0) β-covSlope (A 0) α):ℝ))) 0 := by
  let f := pairKernel (n+1) p xi eta
  let q := (A 0,B 0)
  have df : HasFDerivAt f (fderiv ℝ f q) q := (pairKernel_diff _ _ _ _ ha hb).hasFDerivAt
  have chord := (spinLine_hasDeriv (A 0) α).prodMk (spinLine_hasDeriv (B 0) β)
  have dline : HasFDerivAt f (fderiv ℝ f q) (spinLine (A 0) α 0,spinLine (B 0) β 0) := by simpa using df
  have hh := dline.comp_hasDerivAt 0 chord
  have HD := df.comp_hasDerivAt 0 (hA.prodMk hB)
  apply HD.congr_deriv
  apply hh.unique
  exact full_wedge_tangent n p α β ha hb hx hy

#print axioms pairKernel_diff
#print axioms actual_wedge_orbit_deriv
end
end LQG.SpinFoam
