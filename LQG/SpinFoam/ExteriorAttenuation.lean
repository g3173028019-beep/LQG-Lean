import LQG.SpinFoam.OffShellCoherentChart
import LQG.SpinFoam.AbsoluteSublevelBall

/-! No positive-rate absolute large-spin estimate stronger than ε²² is
possible on any entire fixed noncompact tail (ε is the loss −log|K|).
The certified obstruction concerns the genuine complex integrand BEFORE
integration; it does not contradict the oscillatory Regge asymptotics. -/
namespace LQG.SpinFoam.GroupHessian.OffShell
open Complex Matrix Finset Set Metric Filter MeasureTheory SaturatedFrameVariety
open scoped ContDiff Topology BigOperators ENNReal
noncomputable section
variable (D:VertexDatum)
attribute [local irreducible] F ray endpoint data
theorem frame_cont:Continuous (fun q:LieDomain=>fun i:Tet=>F D i q):=by
  apply continuous_pi;intro i
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr
  have nc:Continuous (fun q:LieDomain=>node q i):=by
    refine Fin.cases continuous_const (fun j=>?_) i;exact (continuous_apply j).comp continuous_fst
  have R:Continuous (fun t:Triple=>raw 1 (readTriple t) 1):=by
    apply continuous_matrix;intro a b
    fin_cases a <;>fin_cases b <;>simp [raw,readTriple,h,hi] <;>fun_prop
  unfold F;change Continuous (fun q:LieDomain=>(raw 1 (readTriple (node q i)) 1)ᴴ*(D.frame i).val)
  exact ((R.comp nc).matrix_conjTranspose).mul continuous_const
theorem rate_smooth:ContDiff ℝ ∞ (fun q=>rate (data D q)):=by
  have N:ContDiff ℝ ∞ Complex.normSq:=(Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have H(ξ:Spinor):ContDiff ℝ ∞ (fun z=>herm z ξ):=by
    have c:ContDiff ℝ ∞ (fun t:ℂ=>star t):=Complex.conjCLE.contDiff
    exact ((c.comp contDiff_fst).mul contDiff_const).add ((c.comp contDiff_snd).mul contDiff_const)
  have p(i:Tet)(e:Face)(ξ:Spinor):ContDiff ℝ ∞ (fun q=>projection (endpoint D i e q) ξ):=
    ((N.comp (H ξ)).comp (endpoints_smooth ..)).div (size_smooth.comp (endpoints_smooth ..)) (fun q=>(sizeSq_pos (nozero D i e q)).ne')
  have r(e:Face):ContDiff ℝ ∞ (fun q=>faceRatio (data D q) e):=by
    unfold data endpoint at *
    exact (p e.1.1 e (D.front e)).mul (p e.1.2 e (antipode (D.back e)))
  unfold rate;change ContDiff ℝ ∞ (fun q=>∏e:Face,(faceRatio (data D q) e)^((data D q).twoSpin e))
  simp only [show ∀q,(data D q).twoSpin=D.twoSpin by intro q;unfold data;rfl]
  exact contDiff_prod (t:=univ) (fun e _=>(r e).pow _)
def tailSet(K:Set (Tet→Frame)):Set LieDomain:={q | (fun i=>F D i q)∉K ∧ (∀i:Fin 4,orderTriple (q.1 i)∈chartStrip) ∧ 0<rate (data D q)}
theorem tail_neighborhood{K:Set (Tet→Frame)}(hk:IsCompact K)(far:D.frame∉K)(sat:rate D=1):tailSet D K∈𝓝 0:=by
  have c:(fun i=>F D i 0)=D.frame:=funext (frame_center D)
  have extn:∀ᶠ q in 𝓝 (0:LieDomain),(fun i=>F D i q)∉K:=(frame_cont D).continuousAt.eventually (hk.isClosed.isOpen_compl.mem_nhds (by simpa [c] using far))
  have strip(i:Fin 4):∀ᶠ q:LieDomain in 𝓝 0,orderTriple (q.1 i)∈chartStrip:=by
    have cont:Continuous (fun q:LieDomain=>orderTriple (q.1 i)):=continuous_pi (fun j=>by fin_cases j <;>simp [orderTriple] <;>fun_prop)
    apply cont.continuousAt.eventually (chart_strip_open.mem_nhds _)
    exact ⟨by simpa [orderTriple] using (neg_lt_zero.mpr Real.pi_pos),by simpa [orderTriple] using Real.pi_pos⟩
  have nz:∀ᶠ q:LieDomain in 𝓝 0,0<rate (data D q):=(rate_smooth D).continuous.continuousAt.eventually (lt_mem_nhds (by change 0<rate (data D 0);rw [center_rate,sat];norm_num))
  exact extn.and ((Filter.eventually_all.mpr strip).and nz)
theorem local_sublevel{U:Set LieDomain}(hu:U∈𝓝 0)(sat:rate D=1):
    ∃c:ℝ,0<c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),ENNReal.ofReal (c*t^44)≤
      ∫⁻q in {q | q∈U ∧ atten D q≤t^2},ENNReal.ofReal (ν D q):=by
  letI :=productVolume_haar
  have ct:rate (data D 0)=1:=(center_rate D).trans sat
  have z:atten D 0=0:=by simp [atten,ct]
  have sm:ContDiffAt ℝ 2 (atten D) 0:=by
    have R:ContDiff ℝ 2 (fun q=>rate (data D q)):=(rate_smooth D).of_le (by norm_num)
    exact ((R.contDiffAt.log (ct ▸ one_ne_zero)).neg).div_const 2
  have mn:IsLocalMin (atten D) 0:=by
    apply Filter.Eventually.of_forall;intro q;rw [z]
    have h:=rate_bounds (data D q);exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos h.1 h.2)) (by norm_num)
  exact AbsoluteSublevel.weighted_ball _ _ sm z mn (density_smooth D).continuous.continuousAt (density_pos D 0) block_dimensions.2.2 hu
theorem every_compact_exterior(ξ η:B)(ux:∀e,sizeSq (ξ e)=1)(uy:∀e,sizeSq (η e)=1)(T:Tet→Frame)(anchor:T 0=1)(sat:saturated T ξ η)(n:Face→ℕ){K:Set (Tet→Frame)}(hk:IsCompact K):
    ∃D:VertexDatum,D.frame 0=1 ∧ D.frame∉K ∧ D.front=ξ ∧ D.back=η ∧ D.twoSpin=n ∧
      ∃c:ℝ,0<c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),ENNReal.ofReal (c*t^44)≤
        ∫⁻q in {q | q∈tailSet D K ∧ atten D q≤t^2},ENNReal.ofReal (ν D q):=by
  obtain ⟨G,h0,far,z,hz⟩:=outside_compact ξ η ux uy T anchor sat hk
  let D:VertexDatum:=⟨G,z,fun e=>(hz e).1,ξ,η,ux,uy,n⟩
  have sat':rate D=1:=by unfold rate;apply Finset.prod_eq_one;intro e he;rw [show faceRatio D e=1 from (hz e).2,one_pow]
  exact ⟨D,h0,far,rfl,rfl,rfl,local_sublevel D (tail_neighborhood D hk far sat') sat'⟩
#print axioms every_compact_exterior
end
end LQG.SpinFoam.GroupHessian.OffShell
