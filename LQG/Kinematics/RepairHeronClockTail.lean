import LQG.Kinematics.RepairHeronTerminalRate
import LQG.Kinematics.RepairHeronDensityTaylorProbes
import LQG.Kinematics.RepairHeronClockTaylor
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The prior actual scalar-time tail proof assembled: the unprojected
polynomial acts on the original finite core, the positive-band flow
is the actual bounded spectral root exponential, and the readout is
the original inverse-rate spectral bin. -/
set_option maxHeartbeats 500000
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open LQG.Kinematics.HilbertGraphInverse
open scoped InnerProductSpace LinearPMap
section Helper
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem clockTaylor_apply (K:H→L[ℂ]H) (hK:Symmetric K) (a A c d r:ℝ)
    (ha:|a|≤A) (hd:0≤d) (hdr:d<r) (hc:r<c)
    (hcollar:∀ z∈spectrum ℂ K, 0≤z.re ∧ ‖z^2-(c:ℂ)‖≤d) (n:ℕ) (x:H) :
    ‖NormedSpace.exp ((-Complex.I*(a:ℂ)) • K) x-
      ∑ k∈Finset.range (n+1), clockCoeff a c k • ((K*K-(c:ℂ) • 1)^k) x‖≤
      clockMajorant A c r*(d/r)^(n+1)*(1-d/r)⁻¹*‖x‖ := by
  let T := NormedSpace.exp ((-Complex.I*(a:ℂ)) • K)-
      ∑ k∈Finset.range (n+1), clockCoeff a c k • (K*K-(c:ℂ) • 1)^k
  have hh : ‖T‖≤_ := operatorClockTaylor K hK a A c d r ha hd hdr hc hcollar n
  have h := (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg x))
  simpa [T] using h
end Helper

variable {Hist : Type*} (cut : Hist → Cut)
variable {S : Submodule ℂ (Space cut)} [CompleteSpace S]

/-- Main finite-degree estimate from section 3 of the prior note,
with the exact physical growth envelope retained. -/
theorem actual_clock_tail_bound (ν : ℝ) (hν : 0<ν)
    (B : finiteCore cut→ₗ[ℂ]finiteCore cut) (Θ : Space cut→ₗ.[ℂ]Space cut)
    (hΘ : IsSelfAdjoint Θ) (hx : densityCore cut ν B≤Θ) (P : PositiveBand cut Θ S)
    (grade:Hist→ℕ) (bounds:RawGradeBounds cut ν B grade) (N:ℕ)
    (χ:finiteCore cut) (hχ:gradeSupported cut grade N χ)
    (η t A c d r:ℝ) (ha:|t/η|≤A) (hd:0≤d) (hdr:d<r) (hc:r<c)
    (hcollar:∀ z∈spectrum ℂ P.K, 0≤z.re ∧ ‖z^2-(c:ℂ)‖≤d)
    (M:ℝ) (hM:0<M)
    (D:SmallSpectralBand (quarterInverseRate cut ν hν P) (Real.sqrt (Real.sqrt M))⁻¹)
    (n:ℕ) :
    ‖D.Z (scalarFlow cut P η t (coreProject cut S χ))‖≤
      (clockMajorant A c r*(d/r)^(n+1)*(1-d/r)⁻¹)*‖χ‖+
      (Real.sqrt (Real.sqrt M))⁻¹*(Real.sqrt (Real.sqrt P.m))⁻¹*
      ((n+1:ℕ)*clockMajorant A c r*bounds.C_V*(1+(N:ℝ)+2*(n:ℝ))*
        (max 1 r⁻¹*((bounds.C+|c|)*(1+(N:ℝ)+2*(n:ℝ))^7))^n*‖χ‖) := by
  let u := polynomialProbe cut ν B c χ (clockCoeff (t/η) c) n
  let u' : (quarterVolume cut ν).domain := ⟨u.val,finite_quarterVolume_domain cut ν u.property⟩
  let ψ := scalarFlow cut P η t (coreProject cut S χ)
  have hr : 0<r := hd.trans_lt hdr
  have hA := clockTaylor_apply P.K P.hs (t/η) A c d r ha hd hdr hc hcollar n
    (coreProject cut S χ)
  have hprob : S.orthogonalProjectionOnto (u':Space cut)=
      ∑ k∈Finset.range (n+1), clockCoeff (t/η) c k •
        ((centeredBand cut P c)^k) (coreProject cut S χ) :=
    polynomialProbe_project cut ν B Θ hΘ hx P c χ _ n
  have hp : ‖coreProject cut S χ‖≤‖χ‖ :=
    S.norm_orthogonalProjectionOnto_apply_le _
  have hf : 0≤clockMajorant A c r*(d/r)^(n+1)*(1-d/r)⁻¹ := by
    have hq : 0≤d/r := by positivity
    have hq1 : d/r<1 := (div_lt_one₀ hr).mpr hdr
    unfold clockMajorant
    positivity
  have h1 : ‖ψ-S.orthogonalProjectionOnto (u':Space cut)‖≤
      clockMajorant A c r*(d/r)^(n+1)*(1-d/r)⁻¹*‖χ‖ := by
    rw [hprob]
    exact hA.trans (mul_le_mul_of_nonneg_left hp hf)
  have h2 := polynomialQuarter_growth cut ν hν B grade bounds c N χ hχ
    (clockCoeff (t/η) c) r (clockMajorant A c r) hr (Real.exp_nonneg _)
    (clockCoefficient_bound ha hr hc) n
  have h3 := actual_tail_approx cut ν hν B Θ hΘ hx P M hM D ψ u'
  have hcoef : 0≤(Real.sqrt (Real.sqrt M))⁻¹*(Real.sqrt (Real.sqrt P.m))⁻¹ := by positivity
  have h2' : ‖quarterVolume cut ν u'‖≤_ := h2
  exact h3.trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2' hcoef))


section TerminalAverage
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The scalar-bin probability is averaged in normalized scalar time.
The earlier actual positive regular-shape probability is m. A single
true terminal rate bin with uniform tail ≤m/4 retains at least m/2,
without a measurement during evolution or commutation with X. -/
theorem terminal_average_retains {Q:H→L[ℂ]H} {δ:ℝ}
    (D:SmallSpectralBand Q δ) (X:H→L[ℂ]H) (hX:‖X‖≤1)
    (μ:Measure ℝ) [IsProbabilityMeasure μ] (ψ:ℝ→H)
    (hψ:∀ᵐ t ∂μ, ‖ψ t‖=1) (m:ℝ)
    (hmargin:m≤∫ t, (inner ℂ (ψ t) (X (ψ t))).re ∂μ)
    (hremoved:∀ᵐ t ∂μ, ‖D.Z (ψ t)‖≤m/4)
    (h₁:Integrable (fun t=>(inner ℂ (ψ t) (X (ψ t))).re) μ)
    (h₂:Integrable (fun t=>(inner ℂ (D.E (ψ t)) (X (D.E (ψ t)))).re) μ) :
    m/2≤∫ t, (inner ℂ (D.E (ψ t)) (X (D.E (ψ t)))).re ∂μ := by
  let f (t:ℝ) := (inner ℂ (ψ t) (X (ψ t))).re
  let g (t:ℝ) := (inner ℂ (D.E (ψ t)) (X (D.E (ψ t)))).re
  have h : ∀ᵐ t ∂μ, f t≤g t +m/2 := by
    filter_upwards [hψ,hremoved] with t ht hp
    have hh := same_event_loss D X hX (ψ t) ht
    change |f t-g t|≤_ at hh
    have he := (le_abs_self (f t-g t)).trans hh
    linarith
  have hI := integral_mono_ae h₁ (h₂.add (integrable_const (m/2))) h
  change (∫ t, f t ∂μ)≤∫ t, g t+m/2 ∂μ at hI
  rw [integral_add h₂ (integrable_const (m/2)),integral_const] at hI
  simp at hI
  change m≤∫ t, f t ∂μ at hmargin
  linarith

#print axioms terminal_average_retains
end TerminalAverage

#print axioms actual_clock_tail_bound
end LQG.Kinematics.HeronPhysicalBand
