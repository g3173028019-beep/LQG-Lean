import LQG.SpinFoam.FresnelDilation
import LQG.SpinFoam.PairedReggeHessian
import LQG.SpinFoam.AngularHessianBlock

/-! Every covered Lorentzian Regge critical configuration now has a
genuine nonzero full tangent-Gaussian coefficient and λ⁻¹² scaling after
all ten EPRL spin factors. Absolute convergence is asserted before the
Abel boundary only. This is the coupled quadratic model, not a proof
of the full nonlinear, noncompact vertex asymptotic. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Filter Set Finset Module Fresnel Benchmark
open scoped Topology Matrix BigOperators
noncomputable section
def reggeBasis:Basis (Fin 44) ℝ LieDomain:=finBasisOfFinrankEq ℝ LieDomain block_dimensions.2.2
def saddleMatrix(S:CriticalConfiguration)(p:Face→ℝ):Sq 44:=hessMatrix (hessian (S.action p)) reggeBasis
def spinFactors(γ:ℝ)(n:Face→ℕ)(m:ℕ):ℂ:=∏e,coherentPhase γ * (↑(n e*m)+1)
def spinLeading(γ:ℝ)(n:Face→ℕ):ℂ:=∏e,coherentPhase γ * (n e:ℂ)

theorem tangent_fresnel(S:CriticalConfiguration)(p:Face→ℝ)(cover:RapidityCover S.D.frame):
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix S p)).det ∧
      ∀Λ:ℝ,0<Λ→Tendsto (fun δ=>quadraticIntegral (damping δ (saddleMatrix S p)) Λ) (𝓝[>] 0) (𝓝 ((2/(Λ:ℂ))^22*a)):=by
  have sym:=fun x y=>(S.action_smooth p).isSymmSndFDerivAt (by simp) x y
  apply actual_quadratic_limit
  · intro i j;exact sym _ _
  · exact genuine_coercive _ sym (S.nonpositive p) reggeBasis
  · exact S.determinant p reggeBasis cover
theorem leading_ne(γ:ℝ){n:Face→ℕ}(pos:∀e,0<n e):spinLeading γ n≠0:=by
  have c:coherentPhase γ≠0:=by intro e;have h:=coherentPhase_norm γ;rw [e,norm_zero] at h;exact (inv_ne_zero Real.pi_ne_zero) h.symm
  exact prod_ne_zero_iff.mpr (fun e _=>mul_ne_zero c (Nat.cast_ne_zero.mpr (pos e).ne'))
theorem tangent_scaling(γ:ℝ)(n:Face→ℕ)(a:ℂ):
    Tendsto (fun m:ℕ=>(m:ℂ)^12*(spinFactors γ n m*((2/(m:ℂ))^22*a))) atTop (𝓝 ((2:ℂ)^22*a*spinLeading γ n)):=by
  have J(e:Face):Tendsto (fun m:ℕ=>coherentPhase γ*((n e:ℂ)+1/m)) atTop (𝓝 (coherentPhase γ*(n e:ℂ))):=by
    simpa only [add_zero] using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℂ)).const_add (n e:ℂ)).const_mul (coherentPhase γ)
  have K:=(tendsto_finsetProd univ (fun e _=>J e)).const_mul ((2:ℂ)^22*a)
  apply K.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have nz:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  have F(e:Face):coherentPhase γ*((n e:ℂ)+1/m)=(coherentPhase γ*(↑(n e*m)+1))/(m:ℂ):=by push_cast;field_simp [nz]
  simp only [F,prod_div_distrib,prod_const,card_univ,face_count]
  unfold spinFactors;field_simp [nz]
theorem physical_quadratic_coefficient(S:CriticalConfiguration)(γ:ℝ)(cover:RapidityCover S.D.frame):
    let p:=shiftLabel γ 0 S.D
    ∃a:ℂ,a≠0 ∧ (2:ℂ)^22*a*spinLeading γ S.D.twoSpin≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix S p)).det ∧
     (∀Λ:ℝ,0<Λ→Tendsto (fun δ=>quadraticIntegral (damping δ (saddleMatrix S p)) Λ) (𝓝[>] 0) (𝓝 ((2/(Λ:ℂ))^22*a))) ∧
     Tendsto (fun m:ℕ=>(m:ℂ)^12*(spinFactors γ S.D.twoSpin m*((2/(m:ℂ))^22*a))) atTop (𝓝 ((2:ℂ)^22*a*spinLeading γ S.D.twoSpin)):=by
  dsimp only
  obtain ⟨a,ne,sq,l⟩:=tangent_fresnel S (shiftLabel γ 0 S.D) cover
  exact ⟨a,ne,mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ne) (leading_ne γ S.positive),sq,l,tangent_scaling γ _ a⟩
#print axioms tangent_fresnel
#print axioms physical_quadratic_coefficient
end
end LQG.SpinFoam.GroupHessian
