import LQG.SpinFoam.ReggePhysicalDensity
import LQG.SpinFoam.ReggeChartLebesgue

/-! The ordered nonlinear limit, now for the actual rescaled face labels,
nonflat spinor and Haar chart densities, an explicit local cutoff, and
product Lebesgue volume. The finite coordinate basis Jacobian cancels the
normalization ambiguity which would result from treating an arbitrary
real basis as orthonormal. No exchange of the m and ε limits is implicit. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Matrix Finset Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
variable (S:CriticalConfiguration)
theorem multiply_kernel(n m:ℕ)(p:ℝ)(ξ η:Spinor)(x:Ends):
    fieldK (n*m) (m*p) ξ η x=fieldK n p ξ η x^m:=by
  simp only [fieldK,coherentKernel,mul_pow,pow_mul]
  congr 1
  rw [←Complex.exp_natCast_mul];congr 1;push_cast;ring
def scaledKernel(p:Face→ℝ)(m:ℕ)(q:LieDomain):ℂ:=∏e,fieldK (S.D.twoSpin e*m) (m*p e) (S.D.front e) (S.D.back e) (S.ends e q)
theorem demodulate(p:Face→ℝ)(m:ℕ)(q:LieDomain):S.scaledKernel p m q/(labelledVertex p S.D)^m=(S.relative p q)^m:=by
  have z:labelledVertex p S.D≠0:=by unfold labelledVertex;apply prod_ne_zero_iff.mpr;intro e _;rw [←S.reference_is_labelled];exact S.reference_nz p e
  unfold scaledKernel; simp only [multiply_kernel,Finset.prod_pow]
  change (∏e,S.K p e q)^m / (labelledVertex p S.D)^m = _
  rw [←div_pow,←S.relative_labelled p q,mul_div_cancel_right₀ _ z]
theorem demodulate_all(p:Face→ℝ)(m:ℕ)(q:LieDomain):S.scaledKernel p m q=(S.relative p q*labelledVertex p S.D)^m:=by
  rw [S.relative_labelled];simp only [scaledKernel,multiply_kernel,Finset.prod_pow,K]
def physicalLocal(p:Face→ℝ)(m:ℕ)(δ:ℝ):ℂ:=∫q:LieDomain,S.scaledKernel p m q/(labelledVertex p S.D)^m*S.cutDensity q*↑(window (m*δ) (linearRead q))
def chartCut:Chart44→ℂ:=fun x=>S.cutDensity (injectReal reggeBasis x)
attribute [local irreducible] cutDensity measureDensity relative labelledVertex saddleMatrix shiftLabel window localIntegral
theorem exact_local(p:Face→ℝ)(m:ℕ)(δ:ℝ):S.physicalLocal p m δ=(basisJacobian:ℝ)*localIntegral (S.chartRelative p) S.chartCut m δ:=by
  rw [physicalLocal,physical_basis_integral,localIntegral];apply congrArg (fun z:ℂ=>((basisJacobian:ℝ):ℂ)*z)
  apply integral_congr_ae;apply ae_of_all;intro x
  dsimp only;rw [S.demodulate p m];unfold chartRelative chartCut
  have J:linearRead (injectReal reggeBasis x)=x:=linearRead.apply_symm_apply x
  rw [J]
attribute [local irreducible] physicalLocal chartCut in
theorem physical_abel(γ:ℝ)(st:StationaryData (shiftLabel γ 0 S.D) S.D)(cover:RapidityCover S.D.frame):
    let p:=shiftLabel γ 0 S.D
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix S p)).det ∧ ∃Q:ℝ→ℂ,
    (∀δ>0,Tendsto (fun m:ℕ=>(m:ℂ)^12*(spinFactors γ S.D.twoSpin m*S.physicalLocal p m δ)) atTop (𝓝 (Q δ))) ∧
    Tendsto Q (𝓝[>] 0) (𝓝 ((basisJacobian:ℝ)*spinLeading γ S.D.twoSpin*((S.measureDensity 0:ℂ)*(2^22*a)))):=by
  have ic:Continuous (injectReal reggeBasis):=linearRead.symm.continuous
  have cm:Measurable S.chartCut:=by unfold chartCut;exact S.cut_meas.comp ic.measurable
  have iz:injectReal reggeBasis 0=0:=map_zero linearRead.symm
  have cc:ContinuousAt S.chartCut 0:=by
    have H:ContinuousAt S.cutDensity (injectReal reggeBasis 0):=by rw [iz];exact S.cut_cont
    unfold chartCut;exact H.comp ic.continuousAt
  have cz:S.chartCut 0=(S.measureDensity 0:ℂ):=by rw [chartCut,iz,S.cut_center]
  have cb(x:Chart44):‖S.chartCut x‖≤2*S.measureDensity 0:=by unfold chartCut;exact S.cut_bound _
  have nz:S.chartCut 0≠0:=by rw [cz,Complex.ofReal_ne_zero];exact (S.measureDensity_pos 0).ne'
  obtain ⟨a,n,det,Q,fix,lim,_⟩:=S.local_nonlinear_regge γ st cover S.chartCut cm cc cb nz
  refine ⟨a,n,det,fun δ=>(basisJacobian:ℝ)*Q δ,?_,?_⟩
  · intro δ d;apply ((fix δ d).const_mul ((basisJacobian:ℝ):ℂ)).congr'
    filter_upwards with m;rw [S.exact_local];ring
  · rw [cz] at lim;simpa only [mul_assoc] using lim.const_mul ((basisJacobian:ℝ):ℂ)
#print axioms physical_abel
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
