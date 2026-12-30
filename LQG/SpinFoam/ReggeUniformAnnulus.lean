import LQG.SpinFoam.ReggeAnnularSymbol
import LQG.SpinFoam.ResolvedAnnularPartition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! After blowing up *both* physical Lorentzian saddle orientations, the
same constant controls all sufficiently small moving annuli (arbitrary
compact angular test avoiding the origin), without a Gaussian window. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Set Filter MeasureTheory Function KernelIBP
open scoped ContDiff Topology
noncomputable section
variable (S:CriticalConfiguration)
attribute [local irreducible] relative action
theorem annular_tube(p:Face→ℝ)(st:StationaryData p S.D)(cov:RapidityCover S.D.frame){T:Set LieDomain}(tc:IsCompact T)(away:0∉T):
    ∃U:Set ℝ,IsOpen U ∧ 0∈U ∧ ∀r∈U,∀y∈T,∃i,radialGrad (S.relative p) (reggeBasis i) (r,y)≠0:=by
  let V(i:Fin 44):Set (ℝ×LieDomain):={q | radialGrad (S.relative p) (reggeBasis i) q≠0}
  have op:IsOpen (⋃i,V i):=isOpen_iUnion (fun i=>isOpen_ne_fun (smooth_radialGrad (S.relative_smooth p) _).continuous continuous_const)
  have incl:({0}:Set ℝ) ×ˢ T ⊆ ⋃i,V i:=by
    rintro ⟨r,y⟩ ⟨hr,hy⟩;change r=0 at hr;subst r
    obtain ⟨i,h⟩:=S.annular_symbol_nz reggeBasis p st cov y (fun eq=>away (eq ▸ hy))
    exact mem_iUnion.mpr ⟨i,h⟩
  obtain ⟨U,W,uo,_,us,ws,inc⟩:=generalized_tube_lemma isCompact_singleton tc op incl
  exact ⟨U,uo,us (mem_singleton _),fun r hr y hy=>mem_iUnion.mp (inc ⟨hr,ws hy⟩)⟩
theorem uniform_true_annulus(p:Face→ℝ)(st:StationaryData p S.D)(cov:RapidityCover S.D.frame)
    (ψ:LieDomain→ℂ)(ps:ContDiff ℝ ∞ ψ)(pc:HasCompactSupport ψ)(away:0∉tsupport ψ):
    ∃d:ℝ,0<d ∧ ∀N:ℕ,∀A:LieDomain→ℂ,ContDiff ℝ ∞ A→∃C:ℝ,0≤C ∧
      ∀ r : ℝ, (0 < r) → (r ≤ d) → ∀ m : ℕ, ((m:ℝ)*r^2)^N*‖∫y:LieDomain,S.relative p (r • y)^m*(ψ y*A (r • y))‖≤C:=by
  letI:=productVolume_haar
  obtain ⟨U,uo,hU,regular⟩:=S.annular_tube p st cov pc away
  obtain ⟨R,Rp,small⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (uo.mem_nhds hU)
  let b:ContDiffBump (0:ℝ):=⟨R/2,R,by positivity,by linarith⟩
  refine ⟨R/2,by positivity,?_⟩;intro N A as
  let a(k:ℝ×LieDomain):ℂ:=(b k.1:ℝ)
  let Z(k:ℝ×LieDomain):ℂ:=a k*ψ k.2*A (k.1 • k.2)
  have za:ContDiff ℝ ∞ a:=Complex.ofRealCLM.contDiff.comp (b.contDiff.comp contDiff_fst)
  have zs:ContDiff ℝ ∞ Z:=(za.mul (ps.comp contDiff_snd)).mul (as.comp (contDiff_fst.smul contDiff_snd))
  have zsub:tsupport Z⊆tsupport b ×ˢ tsupport ψ:=by
    intro k h
    have hwa:=tsupport_mul_subset_left (f:=fun t:ℝ×LieDomain=>a t*ψ t.2) (g:=fun t=>A (t.1 • t.2)) h
    have hr:=tsupport_mul_subset_left (f:=a) (g:=fun t:ℝ×LieDomain=>ψ t.2) hwa
    have hy:=tsupport_mul_subset_right (f:=a) (g:=fun t:ℝ×LieDomain=>ψ t.2) hwa
    have ka:=tsupport_comp_subset_preimage (f:=Prod.fst) (fun r:ℝ=>(b r:ℂ)) continuous_fst hr
    exact ⟨tsupport_comp_subset (g:=fun r:ℝ=>(r:ℂ)) (by norm_num) b ka,tsupport_comp_subset_preimage (f:=Prod.snd) ψ continuous_snd hy⟩
  have zc:HasCompactSupport Z:=(b.hasCompactSupport.prod pc).of_isClosed_subset (isClosed_tsupport _) zsub
  have ok(k:ℝ×LieDomain)(hk:k∈tsupport Z):∃i,radialGrad (S.relative p) (reggeBasis i) k≠0:=by
    have hk':=zsub hk;have Rm:=hk'.1;rw [b.tsupport_eq] at Rm
    exact regular _ (small Rm) _ hk'.2
  obtain ⟨C,c0,cb⟩:=uniform_partition volume reggeBasis (S.relative_smooth p) (S.relative_gradient_zero p st) (S.relative_bounded p) N Z zs zc ok
  refine ⟨C,c0,?_⟩;intro r rp rd m
  have bin:b r=1:=b.one_of_mem_closedBall (by change dist r 0≤R/2;simpa [Real.dist_eq,abs_of_pos rp] using rd)
  simpa only [moment,rescale,Z,a,bin,Complex.ofReal_one,one_mul] using cb r rp m
#print axioms annular_tube
#print axioms uniform_true_annulus
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
