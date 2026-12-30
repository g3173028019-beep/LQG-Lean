import LQG.Canonical.WilsonCurvatureEnergy
import LQG.Continuum.MatrixWeyl
import LQG.Kinematics.CubicRoughHolonomy

/-! Exact moments of the small-loop curvature-square estimator in the
SU(2) projective Haar vacuum. Distinct scales need not be assumed independent.
The faces here really shrink (cubical side 2⁻ⁿ). -/
noncomputable section
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph LQG.Continuum.MatrixClass MeasureTheory Matrix Polynomial

theorem measured_half (g : SU2) : halfTrace g = su2HalfTr g := by
  rw [halfTrace,su2_trace]; simp

theorem mean_half : ∫ g,halfTrace g ∂H=0 := by
  have h:=canonical_U_moment 1
  simp [Chebyshev.U_one,integral_const_mul] at h
  simpa [measured_half] using h

theorem square_half : ∫ g,halfTrace g^2 ∂H=1/4 := by
  have h:=canonical_U_moment 2
  have hs : Integrable (fun g:SU2=>su2HalfTr g^2) H :=
    (continuous_su2HalfTr.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp [Chebyshev.U_two,integral_sub (hs.const_mul 4) (integrable_const (1:ℝ)),integral_const_mul] at h
  simp only [measured_half]
  linarith

/-- Polynomial moment with *arbitrary* subtractive counterterm, not just an
uncentred second moment. -/
theorem haar_affine_square (b k : ℝ) :
    ∫ g,(b-k*halfTrace g)^2 ∂H=b^2+k^2/4 := by
  have hc : Continuous halfTrace := by simpa only [funext measured_half] using continuous_su2HalfTr
  have h1 : Integrable halfTrace H :=hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun g=>halfTrace g^2) H := (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eqn (g : SU2) : (b-k*halfTrace g)^2 = b^2-(2*b*k)*halfTrace g+k^2*(halfTrace g)^2 := by ring
  have hb : Integrable (fun g:SU2=>b^2-(2*b*k)*halfTrace g) H :=
    (integrable_const (b^2)).sub (h1.const_mul _)
  simp_rw [eqn]
  rw [integral_add hb (h2.const_mul _),integral_sub (integrable_const _) (h1.const_mul _)]
  simp [integral_const_mul,mean_half,square_half]; ring

theorem deficit_centered (S c : ℝ) :
    ∫ g,(deficit g S - c)^2 ∂H=((S^2)⁻¹-c)^2+((S^2)⁻¹)^2/4 := by
  have eqn (g : SU2) : deficit g S-c=((S^2)⁻¹-c)-(S^2)⁻¹*halfTrace g := by
    simp only [deficit,div_eq_mul_inv]; ring
  simp_rw [eqn]; exact haar_affine_square _ _

theorem face_centered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω→SU2}
    (h : MeasurePreserving f μ H) (S c : ℝ) :
    ∫ ω,(deficit (f ω) S-c)^2 ∂μ=((S^2)⁻¹-c)^2+((S^2)⁻¹)^2/4 := by
  have cont : Continuous (fun g:SU2=>(deficit g S-c)^2) := by
    simp only [deficit,measured_half]
    exact (((continuous_const.sub continuous_su2HalfTr).div_const _).sub continuous_const).pow _
  have hm := integral_map h.measurable.aemeasurable (cont.aestronglyMeasurable (μ:=μ.map f))
  rw [h.map_eq] at hm; exact hm.symm.trans (deficit_centered S c)

theorem cubic_moment (n : ℕ) (c : ℝ) :
    ∫ a,(deficit (Cubic.face (a n)) ((4:ℝ)⁻¹^n)-c)^2 ∂Cubic.μ =
      ((16:ℝ)^n-c)^2+(256:ℝ)^n/4 := by
  have h:=face_centered (Cubic.face_law.comp (Cubic.marginal n)) ((4:ℝ)⁻¹^n) c
  have first : (((4:ℝ)⁻¹^n)^2)⁻¹=(16:ℝ)^n := by
    rw [← inv_pow,←inv_pow,inv_inv,←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have second : ((16:ℝ)^n)^2=(256:ℝ)^n := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  simpa only [Function.comp_def,first,second] using h

#print axioms deficit_centered
#print axioms cubic_moment
end LQG.Canonical.Plaquette
