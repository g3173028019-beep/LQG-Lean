import LQG.SpinFoam.AnnularGradientScaling

/-! Auxiliary compact amplitude families for resolution of the actual
Regge stationary contour. Their derivatives, compact supports and
bounds are uniform in the physical radial scale. -/
namespace LQG.SpinFoam.KernelIBP
open MeasureTheory Set Filter Function
open scoped Topology ContDiff
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable {P:Type*}[NormedAddCommGroup P][NormedSpace ℝ P][FiniteDimensional ℝ P]
variable [MeasurableSpace E][BorelSpace E] (μ:Measure E)[μ.IsAddHaarMeasure]
def divided(A G:P×E→ℂ)(k:P×E):ℂ:=A k/G k
def tangentAmp(A G:P×E→ℂ)(v:E):P×E→ℂ:=dir (divided A G) (0,v)
theorem div_support(A G:P×E→ℂ):tsupport (divided A G)⊆tsupport A:=by
  apply closure_mono;intro q hq;apply mem_support.mpr;intro z;apply hq;change A q/_=0;rw [z,zero_div]
theorem div_smooth{A G:P×E→ℂ}(a:ContDiff ℝ ∞ A)(g:ContDiff ℝ ∞ G)(nz:∀q∈tsupport A,G q≠0):ContDiff ℝ ∞ (divided A G):=by
  rw [contDiff_iff_contDiffAt];intro q
  by_cases k:q∈tsupport A
  · change ContDiffAt ℝ ∞ (fun q=>A q/G q) q
    simp only [div_eq_mul_inv];exact a.contDiffAt.mul ((contDiffAt_inv (𝕜:=ℝ) (nz q k)).comp q g.contDiffAt)
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp k] with z hz;change A z / _ =0;rw [hz,Pi.zero_apply,zero_div]
theorem tangent_control{A G:P×E→ℂ}(a:ContDiff ℝ ∞ A)(g:ContDiff ℝ ∞ G)(c:HasCompactSupport A)(nz:∀q∈tsupport A,G q≠0)(v:E):
    ContDiff ℝ ∞ (tangentAmp A G v) ∧ HasCompactSupport (tangentAmp A G v) ∧ tsupport (tangentAmp A G v)⊆tsupport A:=by
  have ds:=div_smooth a g nz
  have dc:HasCompactSupport (divided A G):=c.of_isClosed_subset (isClosed_tsupport _) (div_support A G)
  refine ⟨?_,dc.fderiv_apply ℝ (0,v),(tsupport_fderiv_apply_subset ℝ (0,v)).trans (div_support A G)⟩
  exact (ds.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
theorem slice_support{A:P×E→ℂ}(r:P):tsupport (fun y=>A (r,y))⊆Prod.snd '' tsupport A:=by
  intro y h
  exact ⟨(r,y),tsupport_comp_subset_preimage (f:=fun y:E=>(r,y)) A (continuous_const.prodMk continuous_id) h,rfl⟩
theorem slice_compact{A:P×E→ℂ}(a:HasCompactSupport A)(r:P):HasCompactSupport (fun y=>A (r,y)):=by
  exact (a.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) (slice_support r)
theorem slice_dir{A:P×E→ℂ}(a:ContDiff ℝ ∞ A)(v y:E)(r:P):
    dir (fun z=>A (r,z)) v y = dir A (0,v) (r,y):=by
  have D:=((a.differentiable (by simp) _).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) r y)).fderiv
  change fderiv ℝ (A ∘ (fun z:E=>(r,z))) y v=_;rw [D];rfl
theorem family_bound{A:P×E→ℂ}(a:ContDiff ℝ ∞ A)(c:HasCompactSupport A):
    ∃C:ℝ,0≤C ∧ ∀(r:P)(f:E→ℂ),(∀y,‖f y‖≤1)→∀m:ℕ,‖moment μ f (fun y=>A (r,y)) m‖≤C:=by
  let T:=Prod.snd '' tsupport A
  have tc:IsCompact T:=c.image continuous_snd
  obtain ⟨K,B⟩:=c.exists_bound_of_continuousOn a.continuous.continuousOn
  have bound(q:P×E):‖A q‖≤max K 0:=by
    by_cases h:q∈tsupport A
    · exact (B q h).trans (le_max_left ..)
    · rw [image_eq_zero_of_notMem_tsupport h,norm_zero];exact le_max_right .. 
  refine ⟨max K 0*μ.real T,mul_nonneg (le_max_right ..) (by positivity),?_⟩;intro r f hf m
  have O(y:E)(hy:y∉T):f y^m*A (r,y)=0:=by
    rw [image_eq_zero_of_notMem_tsupport (f:=fun y=>A (r,y)) (fun t=>hy (slice_support r t)),mul_zero]
  change ‖∫y,f y^m*A (r,y) ∂μ‖≤_
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero O]
  apply norm_setIntegral_le_of_norm_le_const tc.measure_lt_top;intro y _
  rw [norm_mul,norm_pow]
  exact ((mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hf y)) (norm_nonneg _)).trans_eq (one_mul _)).trans (bound (r,y))
#print axioms tangent_control
#print axioms family_bound
end
end LQG.SpinFoam.KernelIBP
