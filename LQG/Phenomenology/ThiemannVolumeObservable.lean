import LQG.Phenomenology.ThiemannVolumeWallChart
import LQG.Phenomenology.ThiemannVolumeBandSlope

/-! # Volume-mean obstruction for an actual Thiemann-model band packet
Eq. (30) of arXiv:1906.05315v1 determines the *physical* even
coefficients: v=±4N contributes ψ_N cos(2Nb)/√N. A single prepared
spectral band has a nonzero wall slope except possibly at isolated
clocks. No sequence with a finite mean physical volume can represent
this packet near the two sides of the internal de Sitter wall.
We use the paper's positive-frequency spectral representation, not a
claim to reconstruct its complete group-averaging map in Lean. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.QuantumDensity LQG.Phenomenology.TRFourier
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def volumeMeanFinite(ψ:ℕ→ℂ):Prop:=Summable (fun n=>harmonic n*‖ψ n‖^2)
def volumeWave(ψ:ℕ→ℂ)(b:ℝ):ℂ:=∑'n,((Real.cos (2*harmonic n*b)/Real.sqrt (harmonic n):ℝ):ℂ)*ψ n
def energyVector(ψ:ℕ→ℂ)(h:volumeMeanFinite ψ):Hilb:=⟨fun n=>(Real.sqrt (harmonic n):ℂ)*ψ n,by
  apply Memℓp.of_summable (by norm_num:0<(2:ENNReal).toReal)
  simpa only [volumeMeanFinite,ENNReal.toReal_ofNat,Real.rpow_two,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (harm_pos _).le] using h⟩

theorem physical_angular_wave (ψ:ℕ→ℂ)(h:volumeMeanFinite ψ)(b:ℝ):volumeWave ψ b=wave (energyVector ψ h) b:=by
  rw [TRFourier.wave,lp.inner_eq_tsum]
  apply tsum_congr;intro n
  change _=Inner.inner ℂ ((value b n:ℝ):ℂ) ((Real.sqrt (harmonic n):ℂ)*ψ n)
  rw [RCLike.inner_apply,Complex.conj_ofReal,value]
  push_cast
  have S:((Real.sqrt (harmonic n):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (harm_pos n)).ne'
  have e:((Real.sqrt (harmonic n):ℝ):ℂ)^2=(harmonic n:ℂ):=by exact_mod_cast Real.sq_sqrt (harm_pos n).le
  field_simp [S,Complex.ofReal_ne_zero.mpr (harm_pos n).ne'];linear_combination -(Complex.cos ((2:ℂ)*harmonic n*b))*ψ n*e

/-- Only a local version of the original volume/spectral reconstruction
is required, with the exact even Fourier coefficients in (30). -/
def RepresentsAtWall(M:Model)(b s:ℝ)(ψ:ℕ→ℂ):Prop:=∀out:Bool,
    volumeWave ψ (wallB M)=bandProfile b out s 0 ∧
    ∀ᶠ t:ℝ in 𝓝[>] 0,volumeWave ψ (physicalB M out t)=bandProfile b out s t

theorem infinite_volume_if_pulse (M:Model)(b s:ℝ)(hs:pulse s≠0)(ψ:ℕ→ℂ)
    (P:RepresentsAtWall M b s ψ):¬volumeMeanFinite ψ:=by
  intro fin
  have vanished(out:Bool):faceCoef b out=0:=by
    have z:=finite_wall_slope M out (energyVector ψ fin)
    have d:HasDerivAt (bandProfile b out s) ((faceCoef b out:ℂ)*pulse s) 0:=physical_band_slope b out s
    have L:Tendsto (fun t:ℝ=>(bandProfile b out s t-bandProfile b out s 0)/(t:ℂ)) (𝓝[>] 0) (𝓝 ((faceCoef b out:ℂ)*pulse s)):=by
      simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using d.tendsto_slope_zero_right
    have W:Tendsto (fun t:ℝ=>(bandProfile b out s t-bandProfile b out s 0)/(t:ℂ)) (𝓝[>] 0) (𝓝 0):=by
      apply z.congr';filter_upwards [(P out).2] with t ht
      rw [←physical_angular_wave,←physical_angular_wave,(P out).1,ht]
    exact Complex.ofReal_injective ((mul_eq_zero.mp (tendsto_nhds_unique L W)).resolve_right hs)
  have c:Real.cos b=0:=neg_eq_zero.mp (vanished false)
  have v:Real.sin b=0:=neg_eq_zero.mp (vanished true)
  have g:=Real.sin_sq_add_cos_sq b;rw [c,v] at g;norm_num at g

theorem prepared_infinite_volume (M:Model)(b s:ℝ)(hs:s=0 ∨ trClock s 1≠1)(ψ:ℕ→ℂ)
    (P:RepresentsAtWall M b s ψ):¬volumeMeanFinite ψ:=by
  apply infinite_volume_if_pulse M b s _ ψ P
  rcases hs with rfl|h
  · rw [pulse_zero_clock];exact one_ne_zero
  · exact pulse_nonzero h

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.physical_angular_wave
#print axioms LQG.Phenomenology.ThiemannQuantum.prepared_infinite_volume
