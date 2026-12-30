import LQG.SpinFoam.CriticalKernelBlowup
import LQG.SpinFoam.DampedChartIntegral

/-! A local NONLINEAR Lorentzian EPRL saddle coefficient. The first limit
is large common spin m with positive ε, in the original spinor/group kernel
and window exp(−m ε |x|²/2); the second takes ε down to zero. The physical
full vertex has no such window; interchanging these limits is not claimed. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Matrix Filter Finset MeasureTheory Module Fresnel
open scoped Topology BigOperators Matrix
noncomputable section
variable (S:CriticalConfiguration)
def chartRelative(p:Face→ℝ)(x:Chart44):ℂ:=S.relative p (injectReal reggeBasis x)
theorem real_chart_quad(p:Face→ℝ)(x:Chart44):quad (saddleMatrix S p) (rvec x)=hessian (S.action p) (injectReal reggeBasis x) (injectReal reggeBasis x):=by
  rw [real_quad];unfold saddleMatrix
  rw [complex_test _ (fun a b=>(S.action_smooth p).isSymmSndFDerivAt (by simp) a b)]
  simp [rvec,injectReal]
theorem chart_profile(p:Face→ℝ)(x:Chart44)(δ:ℝ):
   Complex.exp (hessian (S.action p) (injectReal reggeBasis x) (injectReal reggeBasis x)/2)*(window δ x:ℂ)=
      Complex.exp (-(1/2:ℝ)*quad (damping δ (saddleMatrix S p)) (rvec x)):=by
  rw [window,ofReal_exp,←Complex.exp_add,real_quad,damping_test,←real_quad,S.real_chart_quad,real_mass]
  unfold squareMass;congr 1;push_cast;ring
theorem fixed_window(p:Face→ℝ)(st:StationaryData p S.D)(ρ:Chart44→ℂ)(rm:Measurable ρ)(rc:ContinuousAt ρ 0){C:ℝ}(rb:∀x,‖ρ x‖≤C){δ:ℝ}(pos:0<δ):
    Tendsto (fun m:ℕ=>(m:ℂ)^22*localIntegral (S.chartRelative p) ρ m δ) atTop
      (𝓝 (ρ 0*quadraticIntegral (damping δ (saddleMatrix S p)) 1)):=by
  have ic:Continuous (injectReal reggeBasis):=reggeBasis.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  have fm:Measurable (S.chartRelative p):=(S.relative_measurable p).comp ic.measurable
  have lim(x:Chart44):Tendsto (fun m:ℕ=>S.chartRelative p (zoom m • x)^m) atTop (𝓝 (Complex.exp (hessian (S.action p) (injectReal reggeBasis x) (injectReal reggeBasis x)/2))):=by
    simpa only [chartRelative,injectReal,map_smul] using S.pointwise_saddle p st (injectReal reggeBasis x)
  have D:=dominated_zoom fm rm rc (fun x=>S.relative_bounded p _) rb lim pos
  suffices E:(∫x:Chart44,Complex.exp (hessian (S.action p) (injectReal reggeBasis x) (injectReal reggeBasis x)/2)*ρ 0*↑(window δ x))=ρ 0*quadraticIntegral (damping δ (saddleMatrix S p)) 1 by rwa [←E]
  rw [quadraticIntegral,←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro x;dsimp only
  rw [mul_comm _ (ρ 0),mul_assoc,S.chart_profile]
theorem spin_ratio(γ:ℝ)(n:Face→ℕ):
    Tendsto (fun m:ℕ=>spinFactors γ n m/(m:ℂ)^10) atTop (𝓝 (spinLeading γ n)):=by
  have j(e:Face):Tendsto (fun m:ℕ=>coherentPhase γ*((n e:ℂ)+1/m)) atTop (𝓝 (coherentPhase γ*(n e:ℂ))):=by
    simpa only [add_zero] using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℂ)).const_add (n e:ℂ)).const_mul (coherentPhase γ)
  apply (tendsto_finsetProd univ (fun e _=>j e)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have nz:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  have F(e:Face):coherentPhase γ*((n e:ℂ)+1/m)=(coherentPhase γ*(↑(n e*m)+1))/(m:ℂ):=by push_cast;field_simp [nz]
  simp only [F,spinFactors,prod_div_distrib,prod_const,card_univ,face_count]
theorem local_nonlinear_regge(γ:ℝ)(st:StationaryData (shiftLabel γ 0 S.D) S.D)(cover:RapidityCover S.D.frame)(ρ:Chart44→ℂ)(rm:Measurable ρ)(rc:ContinuousAt ρ 0){C:ℝ}(rb:∀x,‖ρ x‖≤C)(at0:ρ 0≠0):
    let p:=shiftLabel γ 0 S.D
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix S p)).det ∧
      ∃Q:ℝ→ℂ,(∀δ>0,Tendsto (fun m:ℕ=>(m:ℂ)^12*(spinFactors γ S.D.twoSpin m*localIntegral (S.chartRelative p) ρ m δ)) atTop (𝓝 (Q δ))) ∧
      Tendsto Q (𝓝[>] 0) (𝓝 (spinLeading γ S.D.twoSpin*(ρ 0*(2^22*a)))) ∧ spinLeading γ S.D.twoSpin*(ρ 0*(2^22*a))≠0:=by
  let p:=shiftLabel γ 0 S.D
  obtain ⟨a,ne,hs,t⟩:=tangent_fresnel S p cover
  refine ⟨a,ne,hs,fun δ=>spinLeading γ S.D.twoSpin*(ρ 0*quadraticIntegral (damping δ (saddleMatrix S p)) 1),?_,?_,?_⟩
  · intro δ d;apply ((spin_ratio γ S.D.twoSpin).mul (S.fixed_window p st ρ rm rc rb d)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have nz:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
    field_simp [nz];rfl
  · have l:=((t 1 zero_lt_one).const_mul (ρ 0)).const_mul (spinLeading γ S.D.twoSpin);simpa only [ofReal_one,div_one] using l
  · exact mul_ne_zero (leading_ne γ S.positive) (mul_ne_zero at0 (mul_ne_zero (pow_ne_zero _ (by norm_num)) ne))
#print axioms fixed_window
#print axioms local_nonlinear_regge
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
