import LQG.SpinFoam.AnnularTestFamilies
import LQG.SpinFoam.ReggeAnnularSymbol
import LQG.SpinFoam.PhysicalReggeWindow

/-! Resolving the true Lie/CP¹ relative kernel jointly in r and in its
Gaussian regulator. The latter includes s=0. At the origin the radial
symbol is the verified complex Regge Hessian. The damping is defined
using exactly the quadratic norm used in the evaluated Gaussian. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Set Function MeasureTheory Filter KernelIBP
open scoped ContDiff Topology
noncomputable section
private theorem even_gradient{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{f:E→ℂ}(s:DifferentiableAt ℝ f 0)(h:∀x,f (-x)=f x):fderiv ℝ f 0=0:=by
  let L:=fderiv ℝ f 0
  have N:HasFDerivAt (fun x:E=>-x) (-(ContinuousLinearMap.id ℝ E)) 0:=(hasFDerivAt_id (0:E)).neg
  have D:HasFDerivAt (f ∘ fun x:E=>-x) (L.comp (-(ContinuousLinearMap.id ℝ E))) 0:=(show HasFDerivAt f L (-(0:E)) from by simpa using s.hasFDerivAt).comp 0 N
  have M:=D.congr_of_eventuallyEq (show f=ᶠ[𝓝 (0:E)] (f ∘ fun x:E=>-x) from Eventually.of_forall (fun x=>(h x).symm))
  apply ContinuousLinearMap.ext;intro y
  have t:=congrArg (fun Z:E→L[ℝ]ℂ=>Z y) M.fderiv
  change L y = L (-y) at t;rw [map_neg] at t
  change L y=0;linear_combination (1/2:ℂ)*t
def lieWeight(q:ℝ×LieDomain):ℂ:=(window q.1 (linearRead q.2):ℂ)
theorem lieWeight_smooth:ContDiff ℝ ∞ lieWeight:=by
  have M:ContDiff ℝ ∞ squareMass:=by unfold squareMass;fun_prop
  have Q:ContDiff ℝ ∞ (fun z:ℝ×LieDomain=>squareMass (linearRead z.2)):=M.comp (linearRead.contDiff.comp contDiff_snd)
  unfold lieWeight window;apply Complex.ofRealCLM.contDiff.comp;exact (((contDiff_fst.div_const 2).neg).mul Q).exp
theorem lieWeight_small(s:ℝ)(sp : 0 ≤ s)(q:LieDomain):‖lieWeight (s,q)‖≤1:=by
  have mp:0 ≤ squareMass (linearRead q):=by unfold squareMass;positivity
  have ne:-(s/2)*squareMass (linearRead q)≤0:=mul_nonpos_of_nonpos_of_nonneg (by linarith) mp
  change ‖((Real.exp (-(s/2)*squareMass (linearRead q)):ℝ):ℂ)‖≤1
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr ne
variable (S:CriticalConfiguration)
def dampKernel(p:Face→ℝ)(q:ℝ×LieDomain):ℂ:=S.relative p q.2*lieWeight q
attribute [local irreducible] relative action
theorem dampKernel_smooth(p:Face→ℝ):ContDiff ℝ ∞ (S.dampKernel p):=(S.relative_smooth p|>.comp contDiff_snd).mul lieWeight_smooth
theorem dampKernel_zero(p:Face→ℝ): (fun x=>S.dampKernel p (0,x))=S.relative p:=by funext x;simp [dampKernel,lieWeight,window]
theorem dampKernel_stationary(p:Face→ℝ)(st:StationaryData p S.D)(s:ℝ):
    fderiv ℝ (fun x=>S.dampKernel p (s,x)) 0=0:=by
  let w:=fun x:LieDomain=>lieWeight (s,x)
  have sm:ContDiff ℝ ∞ w:=lieWeight_smooth.comp (contDiff_const.prodMk contDiff_id)
  have even(x:LieDomain):w (-x)=w x:=by simp [w,lieWeight,window,squareMass,map_neg]
  have wg:fderiv ℝ w 0=0:=even_gradient (sm.differentiable (by simp) 0) even
  have D:=((S.relative_smooth p).differentiable (by simp) 0).hasFDerivAt.mul (sm.differentiable (by simp) 0).hasFDerivAt
  change fderiv ℝ (S.relative p*w) 0=0
  rw [D.fderiv,S.relative_gradient_zero p st,wg];apply ContinuousLinearMap.ext;intro v
  change S.relative p 0*0+w 0*0=0;ring
theorem true_two_scale_annulus(p:Face→ℝ)(st:StationaryData p S.D)(cov:RapidityCover S.D.frame)
    (ψ:LieDomain→ℂ)(ps:ContDiff ℝ ∞ ψ)(pc:HasCompactSupport ψ)(away:0∉tsupport ψ):
    ∃d:ℝ,0<d ∧ ∀N:ℕ,∀A:LieDomain→ℂ,ContDiff ℝ ∞ A→∃C:ℝ,0≤C ∧ ∀s∈Icc 0 d,∀r∈Ioc 0 d,
    ∀m:ℕ,((m:ℝ)*r^2)^N*‖∫y:LieDomain,S.dampKernel p (s,r • y)^m*(ψ y*A (r • y))‖≤C:=by
  letI:=productVolume_haar
  refine twin_estimate volume (fun i=>reggeBasis i) (S.dampKernel_smooth p) (S.dampKernel_stationary p st) ?_ ψ ps pc ?_
  · intro s sp x;rw [dampKernel,norm_mul]
    exact ((mul_le_mul_of_nonneg_right (S.relative_bounded p x) (norm_nonneg _)).trans_eq (one_mul _)).trans (lieWeight_small s sp x)
  · intro y hy;obtain ⟨i,nz⟩:=S.annular_symbol_nz reggeBasis p st cov y (fun eq=>away (eq ▸ hy))
    exact ⟨i,by rw [moving_as_radial (S.dampKernel_smooth p),S.dampKernel_zero p];exact nz⟩
#print axioms dampKernel_stationary
#print axioms true_two_scale_annulus
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
