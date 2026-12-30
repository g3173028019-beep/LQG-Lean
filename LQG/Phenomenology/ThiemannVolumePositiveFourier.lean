import LQG.Phenomenology.ThiemannVolumeFourierReconstruction

/-! # Even positive/negative mode pairing with the actual physical volume weight -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.TRFourier LQG.Phenomenology.QuantumDensity MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate ENNReal
noncomputable section
local instance :Fact (0<Real.pi):=⟨Real.pi_pos⟩

theorem plane_pair(n:ℕ)(b:ℝ):
    AddCircle.fourier ((n:ℤ)+1) (b:BCircle)+AddCircle.fourier (-((n:ℤ)+1)) (b:BCircle)=
    2*(Real.cos (2*harmonic n*b):ℂ):=by
  rw [AddCircle.fourier_neg,AddCircle.fourier_coe_apply]
  have e:2*(Real.pi:ℂ)*I*(((n:ℤ)+1:ℤ):ℂ)*(b:ℂ)/(Real.pi:ℂ)=((2*harmonic n*b:ℝ):ℂ)*I:=by
    unfold harmonic;push_cast;field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [e,Complex.add_conj,Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero];push_cast;ring

theorem synthesis_values {F:BCircle→ℂ}(he:∀z,F (-z)=F z)(hf:volumeMeanFinite (actualTape F))(b:ℝ):
    synthesis F (b:BCircle)=coeff F 0+volumeWave (actualTape F) b:=by
  let g:ℤ→ℂ:=fun j=>coeff F j*AddCircle.fourier j (b:BCircle)
  have H:HasSum g (synthesis F (b:BCircle)):=by
    simpa [g] using ((ContinuousMap.evalCLM ℂ (b:BCircle)).hasSum (synthesis_hasSum (all_coeff_summable he hf)))
  have P:Summable (fun n:ℕ=>g ((n:ℤ)+1)):=H.summable.comp_injective (by intro i j e;exact_mod_cast (add_left_inj (1:ℤ)).mp e)
  have N:Summable (fun n:ℕ=>g (-((n:ℤ)+1))):=H.summable.comp_injective (by intro i j e;exact_mod_cast (add_left_inj (1:ℤ)).mp (neg_inj.mp e))
  have z:g 0=coeff F 0:=by simp [g,AddCircle.fourier_zero]
  rw [←H.tsum_eq,tsum_of_add_one_of_neg_add_one P N,z,show _+coeff F 0+_=coeff F 0+((∑'n:ℕ,g ((n:ℤ)+1))+(∑'n:ℕ,g (-((n:ℤ)+1)))) by ring,←P.tsum_add N,volumeWave]
  congr 1;apply tsum_congr;intro n
  simp only [g,even_coeff he,←mul_add,plane_pair]
  unfold actualTape;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (harm_pos n)).ne']

/-- A constant zero Fourier mode cancels in the observable; pointwise
wall-difference data for the continuous representative is sufficient. -/
theorem absent_finite_mean {M:LQG.Phenomenology.FlatFLRW.Model}{b s:ℝ}
    (hs:pulse s≠0){ψ:ℕ→ℂ}
    (P:∀out:Bool,∀ᶠ t:ℝ in 𝓝[>] 0,
      volumeWave ψ (physicalB M out t)-volumeWave ψ (wallB M)=
      bandProfile b out s t-bandProfile b out s 0):¬volumeMeanFinite ψ:=by
  intro fin
  have vanished(out:Bool):faceCoef b out=0:=by
    have z:=finite_wall_slope M out (energyVector ψ fin)
    have L:Tendsto (fun t:ℝ=>(bandProfile b out s t-bandProfile b out s 0)/(t:ℂ)) (𝓝[>] 0) (𝓝 ((faceCoef b out:ℂ)*pulse s)):=by
      simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using (physical_band_slope b out s).tendsto_slope_zero_right
    have W:Tendsto (fun t:ℝ=>(bandProfile b out s t-bandProfile b out s 0)/(t:ℂ)) (𝓝[>] 0) (𝓝 0):=by
      apply z.congr';filter_upwards [P out] with t h
      rw [←physical_angular_wave,←physical_angular_wave,h]
    exact Complex.ofReal_injective ((mul_eq_zero.mp (tendsto_nhds_unique L W)).resolve_right hs)
  have co:Real.cos b=0:=neg_eq_zero.mp (vanished false)
  have si:Real.sin b=0:=neg_eq_zero.mp (vanished true)
  have a:=Real.sin_sq_add_cos_sq b;rw [co,si] at a;norm_num at a

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.synthesis_values
