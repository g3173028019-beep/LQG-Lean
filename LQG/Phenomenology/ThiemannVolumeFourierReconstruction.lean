import LQG.Phenomenology.ThiemannVolumeObservable
import Mathlib.Analysis.Fourier.AddCircle

/-! # Extract the physical volume amplitudes as actual Haar Fourier integrals
If the mean is finite, the angular state has an everywhere continuous
Fourier representative. Uniform reconstruction is derived from the L²
Fourier basis, not taken as an extra hypothesis. The zero Fourier mode
is kept as an arbitrary constant and does not affect the cusp test. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.TRFourier LQG.Phenomenology.QuantumDensity MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate ENNReal
noncomputable section
local instance :Fact (0<Real.pi):=⟨Real.pi_pos⟩
abbrev BCircle:=AddCircle Real.pi
abbrev bMeasure:Measure BCircle:=AddCircle.haarAddCircle
def coeff (F:BCircle→ℂ)(j:ℤ):ℂ:=AddCircle.fourierCoeff F j
def actualTape(F:BCircle→ℂ)(n:ℕ):ℂ:=2*(Real.sqrt (harmonic n):ℂ)*coeff F ((n:ℤ)+1)
def synthesis(F:BCircle→ℂ):C(BCircle,ℂ):=∑'j:ℤ,coeff F j • AddCircle.fourier j

theorem even_coeff {F:BCircle→ℂ}(h:∀z,F (-z)=F z)(j:ℤ):coeff F (-j)=coeff F j:=by
  unfold coeff AddCircle.fourierCoeff
  have H:=integral_neg_eq_self (fun z:BCircle=>AddCircle.fourier (-j) z • F z) bMeasure
  rw [←H];apply integral_congr_ae;apply Eventually.of_forall;intro z
  simp [AddCircle.fourier_apply,h,neg_smul,smul_neg]

theorem positive_coeff_summable {F:BCircle→ℂ}(h:volumeMeanFinite (actualTape F)):
    Summable (fun n:ℕ=>coeff F ((n:ℤ)+1)):=by
  have S:Summable (fun n=>Inner.inner ℂ (evaluation 0 n) ((energyVector (actualTape F) h) n)):=lp.summable_inner ..
  apply (S.mul_left ((2:ℂ)⁻¹)).congr;intro n
  rw [RCLike.inner_apply];change _*((Real.sqrt (harmonic n):ℂ)*(2*(Real.sqrt (harmonic n):ℂ)*_)*conj (value 0 n:ℂ))=_
  rw [conj_ofReal,value];simp only [mul_zero,Real.cos_zero,one_div,Complex.ofReal_inv]
  have e:((Real.sqrt (harmonic n):ℝ):ℂ)^2=(harmonic n:ℂ):=by exact_mod_cast Real.sq_sqrt (harm_pos n).le
  field_simp [Complex.ofReal_ne_zero.mpr (harm_pos n).ne'];linear_combination (coeff F ((n:ℤ)+1))*e

theorem all_coeff_summable {F:BCircle→ℂ}(he:∀z,F (-z)=F z)(h:volumeMeanFinite (actualTape F)):
    Summable (coeff F):=by
  have H:=positive_coeff_summable h
  apply Summable.of_add_one_of_neg_add_one H
  simpa only [even_coeff he] using H

theorem synthesis_hasSum {F:BCircle→ℂ}(H:Summable (coeff F)):
    HasSum (fun j:ℤ=>coeff F j • AddCircle.fourier (T:=Real.pi) j) (synthesis F):=by
  apply Summable.hasSum;apply Summable.of_norm
  simpa only [norm_smul,AddCircle.fourier_norm,mul_one] using H.norm

theorem synthesis_ae {F:BCircle→ℂ}(HF:MemLp F 2 bMeasure)(H:Summable (coeff F)):
    (synthesis F:BCircle→ℂ)=ᵐ[bMeasure] F:=by
  let G:=HF.toLp F
  have ch(i:ℤ):AddCircle.fourierCoeff G i=coeff F i:=by
    apply integral_congr_ae;filter_upwards [HF.coeFn_toLp] with z hz
    change AddCircle.fourier (-i) z • G z=AddCircle.fourier (-i) z • F z
    rw [show G z=F z from hz]
  have ht:=((ContinuousMap.toLp (E:=ℂ) 2 bMeasure ℂ).hasSum (synthesis_hasSum H))
  have v:=AddCircle.hasSum_fourier_series_L2 G
  simp only [ch] at v
  have result:ContinuousMap.toLp (E:=ℂ) 2 bMeasure ℂ (synthesis F)=G:=by
    apply HasSum.unique _ v
    simpa only [map_smul] using ht
  have e:=ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) bMeasure (synthesis F)
  rw [result] at e;exact e.symm.trans HF.coeFn_toLp

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.synthesis_ae
#print axioms LQG.Phenomenology.ThiemannQuantum.all_coeff_summable
