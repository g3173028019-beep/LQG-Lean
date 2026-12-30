import LQG.Continuum.MatrixWeyl
import LQG.Continuum.PhysicalDelta
/-! Integrals on the actual compact matrix group, including non-class
observables. Conjugating and averaging a test over normalized Haar
does not change a central face response. The signed two-center
asymptotics can therefore be lifted beyond radial observables. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology Interval
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph Angular CenterResidue

theorem canonical_half_circle (f:ℝ→ℝ) (hf:Continuous f) :
    ∫ g, f (su2HalfTr g) ∂H =
       (2/Real.pi) * ∫ u in (0:ℝ)..Real.pi, f (cos u) * sin u ^ 2 := by
  let F:=fun u:ℝ=>f (cos u)*sin u^2
  have hc:Continuous F := (hf.comp continuous_cos).mul (continuous_sin.pow 2)
  have hr : (∫ u in Real.pi..2*Real.pi,F u) = ∫ u in (0:ℝ)..Real.pi,F u := by
    have h:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi) F (2*Real.pi)
    rw [show 2*Real.pi-Real.pi=Real.pi by ring,sub_zero] at h
    rw [←h]; apply intervalIntegral.integral_congr;intro u hu
    simp [F,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
  rw [canonical_weyl f hf]
  change (1/Real.pi)*(∫ u in (0:ℝ)..2*Real.pi,F u)=(2/Real.pi)*(∫u in (0:ℝ)..Real.pi,F u)
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (a:=0) (b:=Real.pi))
      (hc.intervalIntegrable (a:=Real.pi) (b:=2*Real.pi)),hr]
  ring

def response (l:ℝ) (m:ℕ) (φ:SU2→ℝ) :=
  ∫ g:SU2,height l m (su2HalfTr g)*φ g ∂H

theorem radial_response (l:ℝ) (m:ℕ) {f:ℝ→ℝ} (hf:Continuous f) :
    response l m (fun g=>f (su2HalfTr g)) = classMean l f m := by
  have hh : Continuous (height l m) := by unfold height;fun_prop
  simpa [response,classMean,density,orient] using canonical_half_circle (fun x=>height l m x*f x) (hh.mul hf)

def classAverage (φ:SU2→ℝ) (g:SU2) := ∫ h:SU2,φ (h*g*h⁻¹) ∂H

theorem continuous_classAverage {φ:SU2→ℝ} (hf:Continuous φ) : Continuous (classAverage φ) := by
  have hc : Continuous (Function.uncurry (fun g h:SU2=>φ (h*g*h⁻¹))) :=
    hf.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
  change Continuous (fun x:SU2=>∫ y:SU2,φ (y*x*y⁻¹) ∂H)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=H) hc (s:=Set.univ) isCompact_univ)

theorem classAverage_invariant (φ:SU2→ℝ) (h g:SU2) : classAverage φ (h*g*h⁻¹)=classAverage φ g := by
  change (∫ k:SU2,φ (k*(h*g*h⁻¹)*k⁻¹) ∂H)=_
  have he (k:SU2) : k*(h*g*h⁻¹)*k⁻¹=(k*h)*g*(k*h)⁻¹ := by group
  simp_rw [he]
  exact integral_mul_right_eq_self (μ:=H) (fun k=>φ (k*g*k⁻¹)) h

theorem classAverage_one (φ:SU2→ℝ) : classAverage φ 1=φ 1 := by simp [classAverage]

theorem conjugate_integral (f:SU2→ℝ) (k:SU2) :
    (∫ g:SU2,f (k*g*k⁻¹) ∂H)=∫ g:SU2,f g ∂H := by
  have h1:=integral_mul_left_eq_self (μ:=H) (fun g=>f (g*k⁻¹)) k
  have h2:=integral_mul_right_eq_self (μ:=H) f k⁻¹
  exact h1.trans h2

theorem response_classAverage (l:ℝ) (m:ℕ) {φ:SU2→ℝ} (hf:Continuous φ) :
    response l m (classAverage φ)=response l m φ := by
  let w:=fun g:SU2=>height l m (su2HalfTr g)
  have hh:Continuous (height l m) := by unfold height;fun_prop
  have hw:Continuous w := hh.comp continuous_su2HalfTr
  let F:=fun g k:SU2=>w g*φ (k*g*k⁻¹)
  have hc:Continuous F.uncurry := (hw.comp continuous_fst).mul
    (hf.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv))
  have h1 (g:SU2) : w g*classAverage φ g=∫ k,F g k ∂H :=
    (integral_const_mul (μ:=H) (w g) (fun k=>φ (k*g*k⁻¹))).symm
  have h2 (k:SU2) : (∫ g,F g k ∂H)=response l m φ := by
    have e (g:SU2) : F g k=(fun u=>w u*φ u) (k*g*k⁻¹) := by
      dsimp [F,w]; rw [su2HalfTr_conj]
    exact (congrArg (fun z:SU2→ℝ=>∫ u,z u ∂H) (funext e)).trans (conjugate_integral (fun u=>w u*φ u) k)
  calc response l m (classAverage φ) = ∫ g:SU2, (∫ k:SU2,F g k ∂H) ∂H :=
          congrArg (fun z:SU2→ℝ => ∫ u,z u ∂H) (funext h1)
       _ = ∫ k:SU2,(∫ g:SU2,F g k ∂H) ∂H :=
          integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)
       _ = ∫ _k:SU2,response l m φ ∂H := congrArg (fun z:SU2→ℝ=>∫ k,z k ∂H) (funext h2)
       _ = _ := by simp

theorem torus_zero : torusExp 0=1 := by
  apply Subtype.ext;change (Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) ℂ)=1
  ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply]
  
theorem boundary_one (φ:SU2→ℝ) :
    classAverage φ (torusExp (arccos 1))=φ 1 := by rw [arccos_one,torus_zero,classAverage_one]

def groupExpectation (l:ℝ) (m:ℕ) (φ:SU2→ℝ) := response l m φ/response l m (fun _=>1)

theorem reduce_response (l:ℝ) (m:ℕ) {φ:SU2→ℝ} (hc:Continuous φ) :
    response l m φ=classMean l (fun x=>classAverage φ (torusExp (arccos x))) m := by
  rw [←response_classAverage l m hc,←radial_response l m (f:=fun x=>classAverage φ (torusExp (arccos x)))
    ((continuous_classAverage hc).comp (continuous_torusExp.comp continuous_arccos))]
  exact congrArg (response l m) (funext fun g=>su2_eq_of_isClassFunction (classAverage φ) (classAverage_invariant φ) g)

theorem balanced_matrix_limit {t:ℝ} (ht:t∈band) (h0:eta t=0) {φ:SU2→ℝ} (hf:Continuous φ) :
    Tendsto (fun m:ℕ=>groupExpectation (t^3/4) m φ) atTop (𝓝 (φ 1)) := by
  have h := response_at_identity (g:=fun x=>classAverage φ (torusExp (arccos x))) ht h0 ((continuous_classAverage hf).comp (continuous_torusExp.comp continuous_arccos))
  rw [boundary_one] at h
  apply h.congr;intro m
  change classMean _ _ m/classMean _ _ m=response _ m φ/response _ m _
  rw [reduce_response _ m hf]
  have e := radial_response (t^3/4) m (f:=fun _=>1) continuous_const
  rw [e]
#print axioms canonical_half_circle
#print axioms response_classAverage
#print axioms balanced_matrix_limit
end LQG.Continuum.MatrixClass
