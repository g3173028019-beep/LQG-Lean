import LQG.Phenomenology.ThiemannQuantumPackets
import LQG.Phenomenology.ThiemannRiggingBand
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Quadratic and linearized TR shell representations after dressing
ω=c k with c=√(12πG)>0. The positive scalar branch of p²−ω² has
measure dk/(2 c k) rather than dk. These two *physical* realizations
are equivalent by multiplication by √(2 c k); in particular the bare
kinematic threshold divergence is not inequivalence of cosmologies.
Working with actual strongly measurable representatives avoids assigning
meaning to evaluation of an L² equivalence class at zero frequency. -/
namespace LQG.Phenomenology.ThiemannRigging.Dressed
open MeasureTheory Filter Set Complex
open LQG.Phenomenology.ThiemannQuantum
open scoped ComplexConjugate
noncomputable section

def jac (c k : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1/(2*c*k))
def raw (c : ℝ) : Measure ℝ := momMeasure.withDensity (jac c)
def scale (c k : ℝ) : ℝ := Real.sqrt (2*c*k)
def dress (c : ℝ)(f:ℝ→ℂ)(k:ℝ):ℂ := (scale c k:ℂ)*f k
def undress (c : ℝ)(g:ℝ→ℂ)(k:ℝ):ℂ := (scale c k:ℂ)⁻¹*g k
def symbolPair (M f g:ℝ→ℂ)(k:ℝ):ℂ := conj (f k)*M k*g k

private theorem jm (c:ℝ):Measurable (jac c):=by unfold jac;fun_prop
private theorem jf (c:ℝ):∀ᵐ k ∂momMeasure,jac c k<∞:=
  Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
private theorem jpos {c k:ℝ}(C:0<c)(K:0<k):0<1/(2*c*k):=by positivity
private theorem jreal {c k:ℝ}(C:0<c)(K:0<k):(jac c k).toReal=1/(2*c*k):=
  ENNReal.toReal_ofReal (jpos C K).le
private theorem weighted_sq {c k:ℝ}(C:0<c)(K:0<k):
    (jac c k).toReal*(scale c k)^2=1:=by
  rw [jreal C K,scale,Real.sq_sqrt (show 0≤2*c*k by positivity)]
  field_simp
private theorem measurable_dress {c:ℝ}{f:ℝ→ℂ}(F:Measurable f):Measurable (dress c f):=by
  unfold dress scale;fun_prop
private theorem measurable_undress {c:ℝ}{f:ℝ→ℂ}(F:Measurable f):Measurable (undress c f):=by
  unfold undress scale;fun_prop

/-- No extra positive-measure null subspace is created or removed by
the Jacobian; the single point k=0 was never part of the physical dk space. -/
theorem raw_ae_iff {c:ℝ}(C:0<c){p:ℝ→Prop}:
    (∀ᵐ k ∂raw c,p k)↔(∀ᵐ k ∂momMeasure,p k):=by
  rw [raw,ae_withDensity_iff (jm c)]
  constructor
  · intro h
    filter_upwards [h,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k H K
    exact H (ENNReal.ofReal_pos.2 (jpos C K)).ne'
  · intro h;filter_upwards [h] with k H;exact fun _=>H

private theorem weighted_norm {c k:ℝ}(C:0<c)(K:0<k)(f:ℝ→ℂ):
    ‖dress c f k‖^2*(jac c k).toReal=‖f k‖^2:=by
  simp only [dress,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow]
  linear_combination ‖f k‖^2 * weighted_sq C K

theorem dressed_mem_iff {c:ℝ}(C:0<c){f:ℝ→ℂ}(F:Measurable f):
    MemLp (dress c f) 2 (raw c) ↔ MemLp f 2 momMeasure:=by
  rw [memLp_two_iff_integrable_sq_norm (measurable_dress F).aestronglyMeasurable,
      memLp_two_iff_integrable_sq_norm F.aestronglyMeasurable,raw,
      integrable_withDensity_iff (jm c) (jf c)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k K
  exact weighted_norm C K _

private theorem scaled_pair {c k:ℝ}(C:0<c)(K:0<k)(M f g:ℝ→ℂ):
    (jac c k).toReal • symbolPair M (dress c f) (dress c g) k=symbolPair M f g k:=by
  rw [Complex.real_smul]
  simp only [symbolPair,dress,map_mul,conj_ofReal]
  calc _ = (((jac c k).toReal*(scale c k)^2:ℝ):ℂ)*(conj (f k)*M k*g k):=by push_cast;ring
       _ = _ :=by rw [weighted_sq C K,Complex.ofReal_one,one_mul]

/-- Establish both domains, not just equality of two totalized integrals.
The symbol may be a spectral time evolution, a β-dependent reflection,
or an unbounded spectral observable on its actual form domain. -/
theorem form_domain {c:ℝ}(C:0<c)(M f g:ℝ→ℂ):
    Integrable (symbolPair M (dress c f) (dress c g)) (raw c) ↔
    Integrable (symbolPair M f g) momMeasure:=by
  rw [raw,integrable_withDensity_iff_integrable_smul' (jm c) (jf c)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k K
  exact scaled_pair C K M f g

theorem physical_matrix_element {c:ℝ}(C:0<c)(M f g:ℝ→ℂ):
    (∫k,symbolPair M (dress c f) (dress c g) k ∂raw c)=
    ∫k,symbolPair M f g k ∂momMeasure:=by
  rw [raw,integral_withDensity_eq_integral_toReal_smul (jm c) (jf c)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k K
  exact scaled_pair C K M f g

theorem physical_preimages {c:ℝ}(C:0<c)(g:ℝ→ℂ)(G:Measurable g)(H:MemLp g 2 (raw c)):
    ∃ f:ℝ→ℂ,Measurable f ∧ MemLp f 2 momMeasure ∧ dress c f=ᵐ[raw c] g:=by
  have A:dress c (undress c g)=ᵐ[raw c] g:=by
    apply (raw_ae_iff C).2
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k K
    have z:(scale c k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.2 (show 0<2*c*k by positivity)).ne'
    simp [dress,undress,←mul_assoc,z]
  have U:=measurable_undress (c:=c) G
  exact ⟨undress c g,U,(dressed_mem_iff C U).1 (H.congr A.symm),A⟩

theorem reflected_forms {c:ℝ}(C:0<c)(β:ℝ)(f:ℝ→ℂ):
    (∫k,symbolPair (multiplier β) (dress c f) (dress c f) k ∂raw c)=
    ∫k,symbolPair (multiplier β) f f k ∂momMeasure:=
  physical_matrix_element C _ _ _

end
end LQG.Phenomenology.ThiemannRigging.Dressed
#print axioms LQG.Phenomenology.ThiemannRigging.Dressed.physical_preimages
#print axioms LQG.Phenomenology.ThiemannRigging.Dressed.reflected_forms
