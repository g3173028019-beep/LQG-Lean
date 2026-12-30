import LQG.Canonical.ChangingSpinWordSections

/-! Construct a scalar probability measure for any particular finite creation
history from true principal sections and tightness. No external spectral measure
or cyclicity assumption. Absolute continuity is a separate issue. -/
namespace LQG.Canonical.ChangingSpinTree.WordLaw
noncomputable section
open MeasureTheory Set Finset Filter
open scoped Topology InnerProductSpace
def StieltjesAt (g:ℝ) (p:Word) (μ:Measure ℝ):Prop:=
  ∀c r:ℝ,0<r→∃u:H,(u,spectralZ c r •u+ket p)∈G g ∧ (u p).im=∫t,poisson c r t ∂μ
theorem tight (g:ℝ) (p:Word) : IsTightMeasureSet
    {((μ:ProbabilityMeasure ℝ):Measure ℝ) | μ∈Set.range (finiteLaw g p)}:=by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le];intro ε hε
  by_cases top:ε=⊤
  · exact ⟨∅,isCompact_empty,fun _ _=>top ▸ le_top⟩
  let M:ℝ:=‖column g p‖^2;let a:=ε.toReal;let R:=1+M/a
  have ha:0<a:=ENNReal.toReal_pos hε.ne' top
  have hM:0≤M:=sq_nonneg _
  have ge:1≤R:=by dsimp [R];linarith only [div_nonneg hM ha.le]
  have hR:0<R:=lt_of_lt_of_le (by norm_num) ge
  refine ⟨Icc (-R) R,isCompact_Icc,?_⟩;rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  let μ:Measure ℝ:=finiteLaw g p n
  have sub:(Icc (-R) R)ᶜ⊆{x:ℝ|R≤x^2}:=by
    intro x hx;change ¬(-R≤x ∧ x≤R) at hx;change R≤x^2
    by_cases l:-R≤x
    · have u:R<x:=lt_of_not_ge (fun h=>hx ⟨l,h⟩)
      nlinarith only [u,ge,mul_nonneg (show 0≤x-1 by linarith) (show 0≤x by linarith)]
    · have u:x< -R:=lt_of_not_ge l
      nlinarith only [u,ge,mul_nonneg (show 0≤-x-1 by linarith) (show 0≤-x by linarith)]
  have hi:Integrable (fun t:ℝ=>t^2) μ:=FiniteBorn.law_integrable (eigen g (cut p n))
    (levels g (cut p n)) (basisKet p n) _
  have mark:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun t:ℝ=>t^2)
    (Eventually.of_forall fun t=>sq_nonneg t) hi R
  rw [show (∫t,t^2 ∂μ)=M from second g p n] at mark
  have k:R*μ.real (Icc (-R) R)ᶜ≤M:=
    (mul_le_mul_of_nonneg_left (measureReal_mono sub (by finiteness)) hR.le).trans mark
  have ma:M≤R*a:=by dsimp [R];rw [add_mul,one_mul,div_mul_cancel₀ _ ha.ne'];linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) top).mp
  exact (mul_le_mul_iff_right₀ hR).mp (k.trans ma)
theorem cofinal (p:Word) : Tendsto (cut p) atTop atTop := by
  apply depth_cofinal.comp
  exact tendsto_atTop.2 fun b=>eventually_atTop.2 ⟨b,by intro j hj;omega⟩
theorem cluster (g:ℝ) (p:Word) (μ:ProbabilityMeasure ℝ) {k:ℕ→ℕ} (hk:StrictMono k)
    (h:Tendsto (fun n=>finiteLaw g p (k n)) atTop (𝓝 μ)) : StieltjesAt g p μ:=by
  intro c r hr
  obtain ⟨u,hu⟩:=all_sources g c r hr (ket p)
  let z:=spectralZ c r
  have lim:Tendsto (fun n=>finiteGreen g (cut p (k n)) z (ket p)) atTop (𝓝 u):=
    (principal_resolvent g c r hr _ _ hu).comp ((cofinal p).comp hk.tendsto_atTop)
  have ev:Tendsto (fun n=>finiteGreen g (cut p (k n)) z (ket p) p) atTop (𝓝 (u p)):=by
    simpa only [ket_eval] using (tendsto_const_nhds (x:=ket p)).inner (𝕜:=ℂ) lim
  have ii:=Complex.continuous_im.continuousAt.tendsto.comp ev
  have ww:=(ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) (boundedPoisson c r hr)
  change Tendsto (fun n=>∫t,poisson c r t ∂(finiteLaw g p (k n):Measure ℝ))
    atTop (𝓝 (∫t,poisson c r t ∂(μ:Measure ℝ))) at ww
  simp_rw [poisson_row g c r hr p] at ww
  exact ⟨u,hu,tendsto_nhds_unique ii ww⟩
theorem exists_law (g:ℝ) (p:Word) : ∃μ:ProbabilityMeasure ℝ,StieltjesAt g p μ:=by
  obtain ⟨μ,_,k,hk,h⟩:=(isCompact_closure_of_isTightMeasureSet (tight g p)).tendsto_subseq
    (x:=finiteLaw g p) (fun n=>subset_closure (Set.mem_range_self n))
  exact ⟨μ,cluster g p μ hk h⟩
#print axioms exists_law
end
end LQG.Canonical.ChangingSpinTree.WordLaw
