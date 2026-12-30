import LQG.SpinFoam.NonstationaryReggeAnnulus
import LQG.SpinFoam.CompactNonstationaryCover
import LQG.SpinFoam.PhysicalReggeWindow

/-! Local leading-term cutoff independence for the **undamped** physical
spin-multiplied kernels. Two fixed smooth compact tests in the isolated
saddle chart which agree near its center differ by O(m^{-N}) for every
N, including the normalization from the ten face factors. This does not
yet compute the undamped local limit or give noncompact tail bounds. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Set Filter Finset MeasureTheory KernelIBP Function
open scoped ContDiff Topology
noncomputable section
variable (S:CriticalConfiguration)
attribute [local irreducible] relative action labelledVertex spinFactors scaledKernel
theorem compact_patch_bound(p:Face→ℝ)(st:StationaryData p S.D)(cover:RapidityCover S.D.frame):
    ∃U:Set LieDomain,IsOpen U ∧ 0∈U ∧ ∀N:ℕ,∀A:LieDomain→ℂ,ContDiff ℝ ∞ A→HasCompactSupport A→
    tsupport A⊆U→(0:LieDomain)∉tsupport A→∃C:ℝ,0≤C ∧ ∀m:ℕ,(m:ℝ)^N*‖moment volume (S.relative p) A m‖ ≤ C:=by
  letI:=productVolume_haar
  obtain ⟨U,good,uo,u0⟩:=eventually_nhds_iff.mp (S.no_other_kernel_critical p st cover)
  refine ⟨U,uo,u0,?_⟩;intro N A a ac sub nz
  exact compact_nonstationary volume reggeBasis (S.relative_smooth p) (S.relative_bounded p) N A a ac (fun q hq=>good q (sub hq) (fun e=>nz (e ▸ hq)))
theorem undamped_limit_zero(g:ℕ→ℂ)(h:∃C:ℝ,0≤C ∧ ∀m:ℕ,(m:ℝ)^23*‖g m‖≤C):
    Tendsto (fun m:ℕ=>(m:ℂ)^22*g m) atTop (𝓝 0):=by
  obtain ⟨C,_,hb⟩:=h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _
    (show Tendsto (fun m:ℕ=>C/(m:ℝ)) atTop (𝓝 0) from tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [norm_mul,norm_pow,norm_natCast,le_div_iff₀ (Nat.cast_pos.mpr hm)]
  convert hb m using 1 <;> ring
theorem undamped_test(γ:ℝ)(n:Face→ℕ)(g:ℕ→ℂ)(h:∃C:ℝ,0≤C ∧ ∀m:ℕ,(m:ℝ)^23*‖g m‖≤C):
    Tendsto (fun m:ℕ=>(m:ℂ)^12*(spinFactors γ n m*g m)) atTop (𝓝 0):=by
  have J:=(spin_ratio γ n).mul (undamped_limit_zero g h)
  rw [mul_zero] at J;apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have nz:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne';field_simp [nz]
def bareLocal(p:Face→ℝ)(A:LieDomain→ℂ)(m:ℕ):ℂ:=∫q:LieDomain,S.scaledKernel p m q/(labelledVertex p S.D)^m*A q
theorem true_raw(p:Face→ℝ)(A:LieDomain→ℂ)(m:ℕ):S.bareLocal p A m=moment volume (S.relative p) A m:=by
  simp only [bareLocal,moment,S.demodulate]
theorem cutoff_independence(γ:ℝ)(st:StationaryData (shiftLabel γ 0 S.D) S.D)(cover:RapidityCover S.D.frame):
    let p:=shiftLabel γ 0 S.D
    ∃U:Set LieDomain,IsOpen U ∧ 0∈U ∧ ∀A B:LieDomain→ℂ,
    ContDiff ℝ ∞ A→ ContDiff ℝ ∞ B→HasCompactSupport A→HasCompactSupport B→tsupport A⊆U→tsupport B⊆U→A=ᶠ[𝓝 0] B→
    Tendsto (fun m:ℕ=>(m:ℂ)^12*(spinFactors γ S.D.twoSpin m*(S.bareLocal p A m-S.bareLocal p B m))) atTop (𝓝 0):=by
  let p:=shiftLabel γ 0 S.D
  letI := productVolume_haar
  obtain ⟨U,uo,u0,est⟩:=S.compact_patch_bound p st cover
  refine ⟨U,uo,u0,?_⟩;intro A B a b ac bc au bu same
  have n0:(0:LieDomain)∉tsupport (A-B):=by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [same] with x h;exact sub_eq_zero.mpr h
  have sub:tsupport (A-B)⊆tsupport A∪tsupport B:=by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x nv;by_contra! ne
    have a0:A x=0:=notMem_support.mp (fun ha=>ne (Or.inl (subset_tsupport A ha)))
    have b0:B x=0:=notMem_support.mp (fun hb=>ne (Or.inr (subset_tsupport B hb)))
    apply nv;simp [a0,b0]
  have plus:= (est 23 (A-B) (a.sub b) (ac.sub bc) (sub.trans (union_subset au bu)) n0)
  apply (undamped_test γ S.D.twoSpin _ plus).congr'
  filter_upwards with m
  have ii(X:LieDomain→ℂ)(h:ContDiff ℝ ∞ X)(c:HasCompactSupport X):Integrable (fun q=>(S.relative p q)^m*X q):=
    (((S.relative_smooth p).continuous.pow m).mul h.continuous).integrable_of_hasCompactSupport c.mul_left
  simp only [S.true_raw,moment,Pi.sub_apply,mul_sub,integral_sub (ii A a ac) (ii B b bc)];rfl
#print axioms cutoff_independence
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
