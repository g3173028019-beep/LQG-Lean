import LQG.SpinFoam.RemoveLocalWindow
import LQG.SpinFoam.SmoothPhysicalMeasure
import LQG.SpinFoam.ReggeCutoffIndependence

/-! Genuine unregulated stationary phase for the original Lorentzian
EPRL integrand on one compact saddle neighborhood. The finite coefficient
comes from the actual full 44x44 Hessian, the fixed-frame Haar/CP¹
density and ten face dimensions. No global exhaustion of critical
orbits or noncompact contribution is assumed or implied. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Set MeasureTheory Filter Function Metric KernelIBP Fresnel Finset
open scoped Topology ContDiff BigOperators
noncomputable section
variable (S:CriticalConfiguration)
attribute [local irreducible] relative action bareLocal measureDensity saddleMatrix spinFactors spinLeading dampMoment localIntegral dampKernel chartRelative
theorem fixed_physical_test(p:Face→ℝ)(st:StationaryData p S.D)(A:LieDomain→ℂ)(a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(s:ℝ)(sp:0<s):
    Tendsto (S.dampMoment p A s) atTop (𝓝 (((basisJacobian:ℝ):ℂ)*(A 0*quadraticIntegral (damping s (saddleMatrix S p)) 1))):=by
  let ρ:=fun x:Chart44=>A (injectReal reggeBasis x)
  have ic:Continuous (injectReal reggeBasis):=linearRead.symm.continuous
  have cc:Continuous ρ:=a.continuous.comp ic
  obtain ⟨M,h⟩:=ac.exists_bound_of_continuousOn a.continuous.continuousOn
  have bd(x:Chart44):‖ρ x‖≤ max M 0:=by
    let q:=injectReal reggeBasis x;change ‖A q‖≤_
    by_cases hx:q∈tsupport A
    · exact (h q hx).trans (le_max_left ..)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero];exact le_max_right ..
  have one:=S.fixed_window p st ρ cc.measurable cc.continuousAt bd sp
  have rg:ρ 0=A 0:=congrArg A (map_zero linearRead.symm)
  rw [rg] at one
  apply (one.const_mul ((basisJacobian:ℝ):ℂ)).congr';filter_upwards with m
  unfold dampMoment moment;rw [physical_basis_integral];ring_nf
  congr 2
  unfold localIntegral;apply integral_congr_ae;apply ae_of_all;intro x;dsimp only
  unfold dampKernel chartRelative;simp only [mul_pow,lieWeight_pow,lieWeight,show linearRead (injectReal reggeBasis x)=x from linearRead.apply_symm_apply _]
  have t:=lieWeight_pow s m (injectReal reggeBasis x)
  simp only [lieWeight,show linearRead (injectReal reggeBasis x)=x from linearRead.apply_symm_apply _] at t
  rw [t];dsimp only [ρ];ring
theorem compact_coefficient(p:Face→ℝ)(st:StationaryData p S.D)(cov:RapidityCover S.D.frame):
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix S p)).det ∧ ∃d:ℝ,0<d ∧
    ∀A:LieDomain→ℂ,ContDiff ℝ ∞ A→HasCompactSupport A→tsupport A⊆closedBall 0 d→
    Tendsto (fun m:ℕ=>(m:ℂ)^22*S.bareLocal p A m) atTop (𝓝 (((basisJacobian:ℝ):ℂ)*(A 0*(2^22*a)))):=by
  obtain ⟨a,n,det,F⟩:=tangent_fresnel S p cov
  obtain ⟨B⟩:=core_exists (E:=LieDomain)
  obtain ⟨d,dp,H⟩:=S.bare_comparison p st cov B
  refine ⟨a,n,det,d,dp,?_⟩;intro A as ac sub
  obtain ⟨C,c0,comp⟩:=H A as ac sub
  let Q:=fun s=>((basisJacobian:ℝ):ℂ)*(A 0*quadraticIntegral (damping s (saddleMatrix S p)) 1)
  have ab:Tendsto Q (𝓝[>] 0) (𝓝 (((basisJacobian:ℝ):ℂ)*(A 0*(2^22*a)))):=by
    simpa only [Q,Complex.ofReal_one,div_one] using ((F 1 zero_lt_one).const_mul (A 0)).const_mul ((basisJacobian:ℝ):ℂ)
  have limit:=remove_regulator (S.dampMoment p A) Q _ d dp (S.fixed_physical_test p st A as ac) ab c0 comp
  apply limit.congr';filter_upwards with m;rw [dampMoment,S.dampKernel_zero p,S.true_raw]
theorem physical_undamped(γ:ℝ)(st:StationaryData (shiftLabel γ 0 S.D) S.D)(cov:RapidityCover S.D.frame):
    let p:=shiftLabel γ 0 S.D
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix S p)).det ∧ ∃d:ℝ,0<d ∧
    ∀χ:LieDomain→ℂ,ContDiff ℝ ∞ χ→HasCompactSupport χ→tsupport χ⊆closedBall 0 d→χ 0=1→
    let c:=spinLeading γ S.D.twoSpin*(((basisJacobian:ℝ):ℂ)*(↑(S.measureDensity 0)*(2^22*a)))
    c≠0 ∧ Tendsto (fun m:ℕ=>(m:ℂ)^12*(spinFactors γ S.D.twoSpin m*S.bareLocal p (fun q=>χ q*(S.measureDensity q:ℂ)) m)) atTop (𝓝 c):=by
  let p:=shiftLabel γ 0 S.D
  obtain ⟨a,n,det,d,dp,H⟩:=S.compact_coefficient p st cov
  refine ⟨a,n,det,d,dp,?_⟩;intro χ cs cc sub unit
  let A:=fun q=>χ q*(S.measureDensity q:ℂ)
  have sm:ContDiff ℝ ∞ A:=cs.mul (Complex.ofRealCLM.contDiff.comp S.measureDensity_smooth)
  have C:=H A sm cc.mul_right (tsupport_mul_subset_left.trans sub)
  have Z:A 0=(S.measureDensity 0:ℂ):=by simp [A,unit]
  rw [Z] at C
  refine ⟨mul_ne_zero (leading_ne γ S.positive) (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0<(basisJacobian:ℝ) from by exact_mod_cast basisJacobian_pos))) (mul_ne_zero (Complex.ofReal_ne_zero.mpr (S.measureDensity_pos 0).ne') (mul_ne_zero (by norm_num) n))),?_⟩
  apply ((spin_ratio γ S.D.twoSpin).mul C).congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have nz:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  field_simp [nz];ring
#print axioms compact_coefficient
#print axioms physical_undamped
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
