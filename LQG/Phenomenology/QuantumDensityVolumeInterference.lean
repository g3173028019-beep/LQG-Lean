import LQG.Phenomenology.QuantumDensityPackets

/-! # Volume-indistinguishable physical packets have different density readings
At one scalar-clock slice, take equal amplitude on two adjacent positive
ε=0 sites, with relative unit complex phase z. The volume histogram is
phase blind; the true ordered sLQC density gives 1/2−aₙ Re z rather than
the incoherent 1/2. No distant observer or cosmological data assumed. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity
open Real Complex Filter
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

def halfAmp:ℝ:=(Real.sqrt 2)⁻¹
def barePair (n:ℕ)(z:ℂ):Hilb:=eye n+z • eye (n+1)
def phasePair (n:ℕ)(z:ℂ):Hilb:=(halfAmp:ℂ) • barePair n z

theorem half_square:halfAmp^2=1/2:=by unfold halfAmp;rw [inv_pow,Real.sq_sqrt (by norm_num)];norm_num

theorem sample_eye (n j:ℕ):eye n j=if j=n then 1 else 0:=by
  by_cases h:j=n
  · subst j;simp [eye]
  · simp [eye,lp.single_apply_ne _ _ _ h,h]

theorem density_diagonal (n:ℕ):dimensionlessDensity (eye n) n=(1/2:ℂ):=by
  cases n with
  | zero=>rw [boundary_row];norm_num [sample_eye]
  | succ n=>rw [interior_row];simp [sample_eye]

theorem right_hopping (n:ℕ):dimensionlessDensity (eye (n+1)) n= -(hopping n:ℂ):=by
  cases n with
  | zero=>rw [boundary_row];norm_num [sample_eye]
  | succ n=>rw [interior_row];simp [sample_eye,show n≠n+2 by omega]

theorem left_hopping (n:ℕ):dimensionlessDensity (eye n) (n+1)= -(hopping n:ℂ):=by
  rw [interior_row];simp [sample_eye]

theorem pair_functional (n:ℕ)(z:ℂ)(A:Hilb→L[ℂ]Hilb):
    inner ℂ (phasePair n z) (A (phasePair n z))=
      ((A (eye n) n)+z*(A (eye (n+1)) n)+conj z*(A (eye n) (n+1))+conj z*z*A (eye (n+1)) (n+1))/2:=by
  have hs:(halfAmp:ℂ)^2=1/2:=by
    calc (halfAmp:ℂ)^2=((halfAmp^2:ℝ):ℂ) := (Complex.ofReal_pow _ _).symm
         _ = ((1/2:ℝ):ℂ) := congrArg Complex.ofReal half_square
         _ = 1/2 := by norm_num
  simp only [phasePair,barePair,map_smul,map_add,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,eye_test,Complex.conj_ofReal]
  linear_combination (A (eye n) n+z*A (eye (n+1)) n+conj z*A (eye n) (n+1)+conj z*z*A (eye (n+1)) (n+1))*hs

theorem phase_pair_norm (n:ℕ){z:ℂ}(hz:‖z‖=1):‖phasePair n z‖=1:=by
  have h:=pair_functional n z (1:Hilb→L[ℂ]Hilb)
  change inner ℂ (phasePair n z) (phasePair n z)=((eye n n)+z*(eye (n+1) n)+conj z*(eye n (n+1))+conj z*z*eye (n+1) (n+1))/2 at h
  rw [Complex.conj_mul',hz] at h
  have he:inner ℂ (phasePair n z) (phasePair n z)=1:=h.trans (by simp [sample_eye])
  have hh:‖phasePair n z‖^2=1:=by
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ)];exact congrArg Complex.re he
  nlinarith only [hh,norm_nonneg (phasePair n z)]

theorem same_volume_histogram (n j:ℕ){z:ℂ}(hz:‖z‖=1):
    ‖phasePair n z j‖^2=if j=n ∨ j=n+1 then 1/2 else 0:=by
  change ‖(halfAmp:ℂ)*(eye n j+z*eye (n+1) j)‖^2=_
  rw [sample_eye,sample_eye,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,half_square]
  by_cases h:j=n
  · subst j;simp
  · by_cases h':j=n+1 <;> simp [h,h',hz]

theorem phase_density (n:ℕ){z:ℂ}(hz:‖z‖=1):
    (inner ℂ (phasePair n z) (dimensionlessDensity (phasePair n z))).re=1/2-hopping n*z.re:=by
  rw [pair_functional,density_diagonal,density_diagonal,right_hopping,left_hopping,Complex.conj_mul',hz]
  norm_num [Complex.div_ofNat_re,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im];ring

theorem large_volume_phase {z:ℂ}(hz:‖z‖=1):
    Tendsto (fun n:ℕ=>(inner ℂ (phasePair n z) (dimensionlessDensity (phasePair n z))).re) atTop
      (𝓝 (1/2-z.re/4)):=by
  have h:= (tendsto_const_nhds (x:=(1/2:ℝ))).sub (hopping_tail.mul_const z.re)
  rw [show (1/2:ℝ)-1/4*z.re=1/2-z.re/4 by ring] at h
  simpa only [phase_density _ hz] using h

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.same_volume_histogram
#print axioms LQG.Phenomenology.DensityVolume.large_volume_phase
