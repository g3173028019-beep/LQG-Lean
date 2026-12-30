import LQG.Kinematics.RepairHeronPhysicalBand
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The exact original cumulative proper-time domain criterion from the
prior analytic argument. Use the actual compact band scalar generator
K and actual C=P V^{-1/2} P, not a diagonal replacement of that
compression. Elapsed proper time requires the actual unbounded
R^{1/2} along the full scalar trajectory to be square integrable.
The range factorization identifies that condition exactly with C^{-1}
along the same trajectory, including the almost-everywhere domain
condition. No assertion that this elapsed domain is dense is made. -/
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open LQG.Kinematics.HilbertGraphInverse
open MeasureTheory
open scoped InnerProductSpace LinearPMap ENNReal

section Transfer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem transfer_domain (A B : H→L[ℂ]H) (hA : Symmetric A) (hB : Symmetric B)
    (hBi : Function.Injective B) (c : ℝ) (hb : ∀ t:H, ‖A t‖≤c*‖B t‖) (x:H) :
    A x ∈ (inverseOp B).domain :=
  (inverse_domain B _).mpr (symmetric_range_inclusion B A hB hBi hA c hb ⟨x,rfl⟩)

private def transferLinear (A B : H→L[ℂ]H) (hA : Symmetric A) (hB : Symmetric B)
    (hBi : Function.Injective B) (c : ℝ) (hb : ∀ t:H, ‖A t‖≤c*‖B t‖) : H→ₗ[ℂ]H :=
  (inverseOp B).toFun.comp (A.toLinearMap.codRestrict (inverseOp B).domain
    (transfer_domain A B hA hB hBi c hb))

private theorem transfer_bound (A B : H→L[ℂ]H) (hA : Symmetric A) (hB : Symmetric B)
    (hBi : Function.Injective B) (c : ℝ) (hc : 0≤c)
    (hb : ∀ t:H, ‖A t‖≤c*‖B t‖) (x:H) :
    ‖transferLinear A B hA hB hBi c hb x‖≤c*‖x‖ := by
  let y : (inverseOp B).domain := ⟨A x,transfer_domain A B hA hB hBi c hb x⟩
  exact inverse_preimage_norm B A hB hBi hA c hc hb (inverseOp B y) x
    (inverse_spec B hBi y)

private def transfer (A B : H→L[ℂ]H) (hA : Symmetric A) (hB : Symmetric B)
    (hBi : Function.Injective B) (c : ℝ) (hc : 0≤c)
    (hb : ∀ t:H, ‖A t‖≤c*‖B t‖) : H→L[ℂ]H :=
  (transferLinear A B hA hB hBi c hb).mkContinuous c
    (transfer_bound A B hA hB hBi c hc hb)

private theorem transfer_spec (A B : H→L[ℂ]H) (hA : Symmetric A) (hB : Symmetric B)
    (hBi : Function.Injective B) (c : ℝ) (hc : 0≤c)
    (hb : ∀ t:H, ‖A t‖≤c*‖B t‖) (x:H) :
    B (transfer A B hA hB hBi c hc hb x)=A x :=
  inverse_spec B hBi ⟨A x,transfer_domain A B hA hB hBi c hb x⟩

private def inverseEval (D : H→L[ℂ]H) (x:H) : H := by
  classical
  exact if h:x ∈ (inverseOp D).domain then inverseOp D ⟨x,h⟩ else 0

/-- Almost-everywhere square integrability of the exact partial inverse
is equivalent to existence of a square-integrable genuine preimage. -/
private theorem inverse_integrable_iff (D : H→L[ℂ]H) (hi : Function.Injective D)
    (μ : Measure ℝ) (ψ : ℝ→H) :
    ((∀ᵐ t ∂μ, ψ t∈(inverseOp D).domain) ∧ MemLp (fun t => inverseEval D (ψ t)) 2 μ)
    ↔ ∃ f : ℝ→H, MemLp f 2 μ ∧ ∀ᵐ t ∂μ, D (f t)=ψ t := by
  classical
  constructor
  · rintro ⟨hd,hf⟩
    refine ⟨fun t=>inverseEval D (ψ t),hf,?_⟩
    filter_upwards [hd] with t ht
    rw [inverseEval,dite_eq_left ht]
    exact inverse_spec D hi _
  · rintro ⟨f,hf,he⟩
    have hd : ∀ᵐ t ∂μ, ψ t ∈ (inverseOp D).domain := by
      filter_upwards [he] with t ht
      exact (inverse_domain D _).mpr ⟨f t,ht⟩
    have hfe : f =ᵐ[μ] (fun t=>inverseEval D (ψ t)) := by
      filter_upwards [hd,he] with t hdt het
      apply hi
      rw [het,inverseEval,dite_eq_left hdt]
      exact (inverse_spec D hi ⟨ψ t,hdt⟩).symm
    exact ⟨hd,hf.ae_eq hfe⟩

/-- Exact original compact-band generator exponential: scalar time,
not elapsed proper time. -/
private def boundedClock (K : H→L[ℂ]H) (η t : ℝ) : H→L[ℂ]H :=
  NormedSpace.exp ((-Complex.I*((t/η:ℝ):ℂ)) • K)
end Transfer

variable {Hist : Type*} (cut : Hist → Cut)
variable {S : Submodule ℂ (Space cut)} [CompleteSpace S]

def scalarFlow {Θ : Space cut →ₗ.[ℂ] Space cut}
    (P : PositiveBand cut Θ S) (η t : ℝ) : S→L[ℂ]S :=
  boundedClock P.K η t

def clockMeasure (t₀ : ℝ) : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc 0 t₀)

/-- Exact elapsed-rate quadratic form domain on a true scalar interval:
apply R^{1/2}, not merely instantaneous logarithmic moment readout. -/
def elapsedActualDomain (ν : ℝ) (hν : 0<ν)
    {Θ : Space cut →ₗ.[ℂ] Space cut} (P : PositiveBand cut Θ S)
    (η t₀ : ℝ) (ψ : S) : Prop :=
  let D := HilbertGraphInverse.half (compression cut ν hν S) P.K
  (∀ᵐ t ∂clockMeasure t₀, scalarFlow cut P η t ψ ∈ (inverseOp D).domain) ∧
    MemLp (fun t=>inverseEval D (scalarFlow cut P η t ψ)) 2 (clockMeasure t₀)

/-- The exact equivalent weighted-volume range criterion from the old
analytic cumulative-time note. -/
def elapsedVolumeDomain (ν : ℝ) (hν : 0<ν)
    {Θ : Space cut →ₗ.[ℂ] Space cut} (P : PositiveBand cut Θ S)
    (η t₀ : ℝ) (ψ : S) : Prop :=
  let C := compression cut ν hν S
  (∀ᵐ t ∂clockMeasure t₀, scalarFlow cut P η t ψ ∈ (inverseOp C).domain) ∧
    MemLp (fun t=>inverseEval C (scalarFlow cut P η t ψ)) 2 (clockMeasure t₀)

theorem elapsed_domain_exact (ν : ℝ) (hν : 0<ν)
    (B : finiteCore cut →ₗ[ℂ] finiteCore cut)
    (Θ : Space cut →ₗ.[ℂ] Space cut) (hΘ : IsSelfAdjoint Θ)
    (hx : densityCore cut ν B ≤ Θ) (P : PositiveBand cut Θ S)
    (η t₀ : ℝ) (ψ : S) :
    elapsedActualDomain cut ν hν P η t₀ ψ ↔ elapsedVolumeDomain cut ν hν P η t₀ ψ := by
  let C := compression cut ν hν S
  let D := HilbertGraphInverse.half C P.K
  have hc := compression_symmetric cut ν hν (S:=S)
  have hci := compression_injective cut ν hν B Θ hΘ hx P
  have hd := half_symmetric C P.K
  have hdi := half_injective C P.K (sandwich_nonneg C P.K hc P.hs P.m P.hm.le P.lo)
    (sandwich_injective C P.K hci (injective_of_coercive P.K P.m P.hm P.lo))
  have h1 (x : S) := (bounded_half_comparisons C P.K hc P.hs P.m P.M P.hm P.hM P.lo P.hi x).1
  have h2 (x : S) := (bounded_half_comparisons C P.K hc P.hs P.m P.M P.hm P.hM P.lo P.hi x).2
  let U (t : ℝ) := scalarFlow cut P η t ψ
  change ((∀ᵐ t ∂clockMeasure t₀, U t∈(inverseOp D).domain) ∧
      MemLp (fun t=>inverseEval D (U t)) 2 (clockMeasure t₀)) ↔
    ((∀ᵐ t ∂clockMeasure t₀, U t∈(inverseOp C).domain) ∧
      MemLp (fun t=>inverseEval C (U t)) 2 (clockMeasure t₀))
  rw [inverse_integrable_iff D hdi,inverse_integrable_iff C hci]
  constructor
  · rintro ⟨f,hf,hfe⟩
    let F := transfer D C hd hc hci (Real.sqrt P.M) (Real.sqrt_nonneg _) h1
    refine ⟨F ∘ f,F.comp_memLp' hf,?_⟩
    filter_upwards [hfe] with t ht
    change C (F (f t))=U t
    rw [transfer_spec,ht]
  · rintro ⟨f,hf,hfe⟩
    let F := transfer C D hc hd hdi (Real.sqrt P.m)⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _)) h2
    refine ⟨F ∘ f,F.comp_memLp' hf,?_⟩
    filter_upwards [hfe] with t ht
    change D (F (f t))=U t
    rw [transfer_spec,ht]

/-- Exact integral comparison for the actual two rate preimages whenever
the common trajectory belongs to the elapsed form domain. Extended
nonnegative integral formulation also covers divergent energies. -/
theorem elapsed_norm_compare (ν : ℝ) (hν : 0<ν)
    (B : finiteCore cut →ₗ[ℂ] finiteCore cut)
    (Θ : Space cut →ₗ.[ℂ] Space cut) (hΘ : IsSelfAdjoint Θ)
    (hx : densityCore cut ν B ≤ Θ) (P : PositiveBand cut Θ S)
    (μ : Measure ℝ) (f g : ℝ→S)
    (he : ∀ᵐ t ∂μ, compression cut ν hν S (f t) =
      HilbertGraphInverse.half (compression cut ν hν S) P.K (g t)) :
    ((∫⁻ t, ENNReal.ofReal (‖f t‖^2) ∂μ) ≤ ENNReal.ofReal P.M *
      (∫⁻ t, ENNReal.ofReal (‖g t‖^2) ∂μ)) ∧
    ((∫⁻ t, ENNReal.ofReal (‖g t‖^2) ∂μ) ≤ ENNReal.ofReal P.m⁻¹ *
      (∫⁻ t, ENNReal.ofReal (‖f t‖^2) ∂μ)) := by
  let C := compression cut ν hν S
  let D := HilbertGraphInverse.half C P.K
  have hc := compression_symmetric cut ν hν (S:=S)
  have hci := compression_injective cut ν hν B Θ hΘ hx P
  have hd := half_symmetric C P.K
  have hdi := half_injective C P.K (sandwich_nonneg C P.K hc P.hs P.m P.hm.le P.lo)
    (sandwich_injective C P.K hci (injective_of_coercive P.K P.m P.hm P.lo))
  have h1 (x : S) := (bounded_half_comparisons C P.K hc P.hs P.m P.M P.hm P.hM P.lo P.hi x).1
  have h2 (x : S) := (bounded_half_comparisons C P.K hc P.hs P.m P.M P.hm P.hM P.lo P.hi x).2
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [he] with t ht
    have hh := inverse_preimage_norm C D hc hci hd (Real.sqrt P.M) (Real.sqrt_nonneg _)
      h1 (f t) (g t) ht
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 hh
    rw [mul_pow,Real.sq_sqrt P.hM] at hs
    rw [← ENNReal.ofReal_mul P.hM]
    exact ENNReal.ofReal_le_ofReal hs
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [he] with t ht
    have hh := inverse_preimage_norm D C hd hdi hc (Real.sqrt P.m)⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      h2 (g t) (f t) ht.symm
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))).2 hh
    rw [mul_pow,inv_pow,Real.sq_sqrt P.hm.le] at hs
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr P.hm.le)]
    exact ENNReal.ofReal_le_ofReal hs

#print axioms elapsed_domain_exact
#print axioms elapsed_norm_compare
end LQG.Kinematics.HeronPhysicalBand
