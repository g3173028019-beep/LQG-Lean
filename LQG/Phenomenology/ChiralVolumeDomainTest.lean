import LQG.Phenomenology.ChiralMomentStrip
import Mathlib.Analysis.Fourier.Inversion

/-! # Nonempty-window test for the exact chiral two-moment approximation
A continuous profile derivative cannot be nonzero, have both exponential
volume moments, and have an exactly one-sided Fourier spectrum. This does
not replace the general distributional boundary-value theorem of Kamiński.
It directly tests the existing two-moment theorem against a standard class
of genuine positive-frequency profiles; it is not merely a warning about
a factor of normalization. Analyticity is derived from those same moments
and the transform is inverted, rather than postulated.
-/
namespace LQG.Phenomenology.SpectralDomain

open LQG.Phenomenology.SolvableLQC MeasureTheory Set Filter Topology
open scoped FourierTransform
noncomputable section

theorem packet_is_fourier (f : ℝ→ℂ) (w : ℝ) :
    𝓕 f w=fourierPacket f ((2*Real.pi*w:ℝ):ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold fourierPacket kernel
  congr 1
  funext x
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

theorem zero_from_transform {f : ℝ→ℂ} (hf : Continuous f) {k : ℝ}
    (hk : 0<k) (D : VolumeDomain f k)
    (hz : (fun p : ℝ=>fourierPacket f (p:ℂ))=0) : f=0 := by
  have hn := moment_L1 f hf D (v:=0) (by linarith)
  simp only [zero_mul,Real.exp_zero,mul_one] at hn
  have hi : Integrable f := (integrable_norm_iff hf.aestronglyMeasurable).1 hn
  have hF : 𝓕 f=0 := by
    funext w;rw [packet_is_fourier]
    exact congrFun hz (2*Real.pi*w)
  have hh := hf.fourierInv_fourier_eq hi (hF ▸ integrable_zero _ _ _)
  rw [hF] at hh
  rw [←hh]
  funext x
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  simp

/-- Exact chiral positive frequencies in the ordinary Fourier convention:
vanishing on negative momenta, up to a Lebesgue-null set. -/
def positiveFrequencies (f : ℝ→ℂ) : Prop :=
  ∀ᵐp : ℝ ∂volume, p<0→fourierPacket f (p:ℂ)=0

theorem positive_halfline_incompatible {f : ℝ→ℂ} (hf : Continuous f)
    {k : ℝ} (hk : 0<k) (D : VolumeDomain f k) : ¬positiveFrequencies f := by
  intro hp
  let W:=fun p : ℝ=>fourierPacket f (p:ℂ)
  have ha : AnalyticOnNhd ℝ W univ:=real_packet_analytic hf hk D
  have hc : Continuous W:=continuous_iff_continuousAt.mpr (fun x=>(ha x trivial).continuousAt)
  have he : W=ᵐ[volume.restrict (Iio 0)] (0 : ℝ→ℂ) := by
    change ∀ᵐp : ℝ ∂volume.restrict (Iio 0), W p=0
    rw [ae_restrict_iff' measurableSet_Iio]
    exact hp
  have hOn := Measure.eqOn_open_of_ae_eq he isOpen_Iio hc.continuousOn continuous_zero.continuousOn
  have hz : W=0 := halfline_analytic_zero ha (fun p hp=>hOn hp)
  have hf0 := zero_from_transform hf hk D hz
  have hs := D.support_pos
  rw [hf0] at hs
  simp at hs

/-- Direct two-time exclusion for two continuous derivatives both satisfying
the same two-sided moment conditions under exact |p| clock evolution.
Larger operator domains with only one-sided weight need separate analysis. -/
theorem chiral_two_time_incompatible {f g : ℝ→ℂ} (hf : Continuous f) (hg : Continuous g)
    {k t : ℝ} (hk : 0<k) (ht : t≠0) (Df : VolumeDomain f k) (Dg : VolumeDomain g k) :
    ¬ ((fun p : ℝ=>fourierPacket g (p:ℂ)) =ᵐ[volume]
        fun p=>branch t (|p|)*fourierPacket f (p:ℂ)) := by
  intro he
  have hz := (two_times ht (real_packet_analytic hf hk Df) (real_packet_analytic hg hk Dg) he).1
  have hf0 := zero_from_transform hf hk Df hz
  have hs := Df.support_pos
  rw [hf0] at hs
  simp at hs

end
end LQG.Phenomenology.SpectralDomain

#print axioms LQG.Phenomenology.SpectralDomain.positive_halfline_incompatible
#print axioms LQG.Phenomenology.SpectralDomain.chiral_two_time_incompatible
