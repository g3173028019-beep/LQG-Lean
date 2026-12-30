import LQG.Phenomenology.QuantumDensityBulkLaw

/-! # Large-volume probability law for equal-volume packets with a relative phase
In the bulk limit the angular readout of the state (eₙ+z eₙ₊₁)/√2
has density (1+Re(z) cos θ)/π on [0,π], observed at x=(1−cos θ)/2.
This retains the entire phase response, not just the already computed mean. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity
open Real Complex Filter Set MeasureTheory
open scoped Topology InnerProductSpace Interval ComplexConjugate
noncomputable section

def phaseRead (n:ℕ)(z:ℂ)(f:C(ℝ,ℝ)):ℝ:=(inner ℂ (phasePair n z) (transfer f (phasePair n z))).re
def angularWeight (r θ:ℝ):ℝ:=(1+r*Real.cos θ)/π
def angularRead (r:ℝ)(f:C(ℝ,ℝ)):ℝ:=∫θ in (0:ℝ)..π,f (bulkEnergy θ)*angularWeight r θ

theorem angular_nonnegative {r:ℝ}(hr:|r|≤1)(θ:ℝ):0≤angularWeight r θ:=by
  have hm:|r*Real.cos θ|≤1:=by rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans hr
  unfold angularWeight;apply div_nonneg _ pi_pos.le;linarith [(abs_le.mp hm).1]

theorem angular_read_split (r:ℝ)(f:C(ℝ,ℝ)):angularRead r f=angleRead f 0+r*angleRead f 1:=by
  have h₀:IntervalIntegrable (fun θ:ℝ=>f (bulkEnergy θ)) volume 0 π:=by simpa using angle_integrable f 0
  have h₁:IntervalIntegrable (fun θ:ℝ=>f (bulkEnergy θ)*Real.cos θ) volume 0 π:=by simpa using angle_integrable f 1
  unfold angularRead angularWeight angleRead;simp only [Int.cast_zero,Int.cast_one,zero_mul,one_mul,Real.cos_zero,mul_one]
  simp_rw [show (fun θ:ℝ=>f (bulkEnergy θ)*((1+r*Real.cos θ)/π))=(fun θ=>(f (bulkEnergy θ)+r*(f (bulkEnergy θ)*Real.cos θ))/π) by funext;ring]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add h₀ (h₁.const_mul r),intervalIntegral.integral_const_mul];ring

theorem angular_normalization (r:ℝ):angularRead r 1=1:=by
  rw [angular_read_split];simp [angleRead,integral_cos,pi_ne_zero]

theorem phase_read_bulk {z:ℂ}(hz:‖z‖=1)(f:C(ℝ,ℝ)):
    Tendsto (fun n:ℕ=>phaseRead n z f) atTop (𝓝 (angularRead z.re f)):=by
  have h0 (n:ℕ):movedSite n 0=n:=by simp [movedSite]
  have h1 (n:ℕ):movedSite n 1=n+1:=by unfold movedSite;omega
  have hn:angleRead f (-1)=angleRead f 1:=by simp [angleRead]
  have a:=translated_density_law f 0 0;have b:=translated_density_law f 0 1
  have c:=translated_density_law f 1 0;have d:=translated_density_law f 1 1
  norm_num [translated,h0,h1,hn] at a b c d
  have H:=((((a.add (b.const_mul z)).add (c.const_mul (conj z))).add (d.const_mul (conj z*z))).div_const (2:ℂ))
  have hh:=Complex.continuous_re.continuousAt.tendsto.comp H
  have he:((↑(angleRead f 0)+z*↑(angleRead f 1)+conj z*↑(angleRead f 1)+conj z*z*↑(angleRead f 0))/2:ℂ).re=angularRead z.re f:=by
    rw [angular_read_split,Complex.conj_mul',hz]
    norm_num [Complex.div_ofNat_re,Complex.add_re,Complex.mul_re];ring
  rw [←he];apply hh.congr';filter_upwards [] with n
  simp only [phaseRead,pair_functional];rfl

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.phase_read_bulk
