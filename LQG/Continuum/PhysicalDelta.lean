import LQG.Continuum.HaarScaling
import LQG.Continuum.Refinement
/-! A distributional consequence for the *actual*, interacting-in-occupation,
zero-boost Han face. At a balanced fugacity its normalized signed Haar
response converges on every continuous trace-class test to evaluation at
the identity. This is not strong or weak convergence in the Hilbert
topology, nor a 4D continuum EPRL rigging-map construction. -/
noncomputable section
open Filter Real Polynomial
open scoped BigOperators Topology
namespace LQG.Continuum.Angular
open HanFace CenterResidue

def expectation (l:ℝ) (m:ℕ) (g:ℝ→ℝ) := classMean l g m/classMean l (fun _=>1) m

private theorem unphase {x:ℕ→ℝ} {C:ℝ}
    (h:Tendsto (fun m:ℕ=>(-1:ℝ)^m*x m) atTop (𝓝 C)) :
    Tendsto (fun m:ℕ=>x m-(-1:ℝ)^m*C) atTop (𝓝 0) := by
  have hg (m:ℕ) : ((-1:ℝ)^m)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have he (m:ℕ) : |x m-(-1:ℝ)^m*C|=|(-1:ℝ)^m*x m-C| := by
    rw [show (-1:ℝ)^m*x m-C=(-1:ℝ)^m*(x m-(-1)^m*C) by linear_combination C*(hg m)]
    simp [abs_mul,abs_pow]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd: Tendsto (fun m:ℕ=>(-1:ℝ)^m*x m-C) atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr h
  simpa only [sub_zero,Real.norm_eq_abs,he,abs_zero] using hd.abs

/-- Away from the tuned root both components are kept, with an actual
(−1)^m coefficient for the nontrivial SU(2) center. -/
theorem physical_haar_asymptotic {t:ℝ} (ht:t∈band) {g:ℝ→ℝ} (hg:Continuous g) :
    Tendsto (fun m:ℕ=>scale m*classMean (t^3/4) g m -
      sqrt (2/Real.pi)*(g 1+(-1:ℝ)^m*eta t*g (-1))) atTop (𝓝 0) := by
  let l:=t^3/4
  have hp : Tendsto (fun m:ℕ=>scale m*hemi l false g m) atTop (𝓝 (g 1*radialMass)) := by
    simpa [centerLimit,demodSign,orient,l] using hemi_tendsto ht false hg
  have hm : Tendsto (fun m:ℕ=>(-1:ℝ)^m*(scale m*hemi l true g m)) atTop (𝓝 ((eta t*g (-1))*radialMass)) := by
    simpa [centerLimit,demodSign,orient,l,mul_assoc] using hemi_tendsto ht true hg
  have h:=((tendsto_sub_nhds_zero_iff.mpr hp).add (unphase hm)).const_mul (2/Real.pi)
  rw [add_zero,mul_zero] at h
  apply h.congr
  intro m
  simp only [circle_split l hg,←gaussian_haar_constant,l]
  ring

theorem balanced_haar {t:ℝ} (ht:t∈band) (hz:eta t=0) {g:ℝ→ℝ} (hg:Continuous g) :
    Tendsto (fun m:ℕ=>scale m*classMean (t^3/4) g m) atTop (𝓝 (sqrt (2/Real.pi)*g 1)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  simpa [hz] using physical_haar_asymptotic ht hg

theorem response_at_identity {t:ℝ} (ht:t∈band) (hz:eta t=0) {g:ℝ→ℝ} (hg:Continuous g) :
    Tendsto (fun m:ℕ=>expectation (t^3/4) m g) atTop (𝓝 (g 1)) := by
  have hc:0<sqrt (2/Real.pi) := by positivity
  have h1:Tendsto (fun m:ℕ=>scale m*classMean (t^3/4) (fun _=>1) m) atTop (𝓝 (sqrt (2/Real.pi))) := by
    simpa using balanced_haar ht hz (g:=fun _=>1) continuous_const
  have h := (balanced_haar ht hz hg).div h1 hc.ne'
  have hmod: ∀ᶠ m:ℕ in atTop,
      scale m*classMean (t^3/4) g m/(scale m*classMean (t^3/4) (fun _=>1) m)=expectation (t^3/4) m g := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hsc:scale m≠0 := pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (show 0<m by omega)))
    exact mul_div_mul_left _ _ hsc
  have hEq : sqrt (2/Real.pi)*g 1/sqrt (2/Real.pi)=g 1 := by field_simp [hc.ne']
  simpa only [hEq] using h.congr' hmod

/-- One finite-cutoff law of Haar expectation cannot converge to any
normalizable central Fourier coefficient vector; each spin test is explicit. -/
theorem balanced_distribution :
    ∃ l:ℝ,(5373215/10000000:ℝ)<l ∧ l<(5373341/10000000:ℝ) ∧
       (∀ g:ℝ→ℝ,Continuous g→Tendsto (fun m:ℕ=>expectation l m g) atTop (𝓝 (g 1))) ∧
       ¬∃ u:lp (fun _:ℕ=>ℂ) 2,∀ k:ℕ,
         Tendsto (fun m:ℕ=>(expectation l m (fun x=>(Chebyshev.U ℝ k).eval x):ℂ)) atTop (𝓝 (u k)) := by
  obtain ⟨t,ht,hz,hl,hu⟩ := balanced_exists
  refine ⟨t^3/4,hl,hu,fun _ hg=>response_at_identity ht hz hg,?_⟩
  rintro ⟨u,hu'⟩
  apply Refinement.no_hilbert_vector
  refine ⟨u,?_⟩
  intro k
  have h:=response_at_identity ht hz (Chebyshev.U ℝ (k:ℤ)).continuous
  have hs:=Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have hlim:=tendsto_nhds_unique (hu' k) hs
  simpa [Refinement.delta_single,Function.comp_def] using hlim
#print axioms physical_haar_asymptotic
#print axioms response_at_identity
#print axioms balanced_distribution
end LQG.Continuum.Angular
