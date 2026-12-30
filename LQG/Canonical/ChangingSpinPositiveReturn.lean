import LQG.Canonical.ChangingSpinBareWidth
import LQG.Canonical.ChangingSpinRelationalDecay
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform
theorem poisson_order {c r t:ℝ}(hc:0≤c)(hr:0<r)(ht:t≤0):poisson c r t≤poisson (-c) r t:=by
  unfold poisson
  apply div_le_div_of_nonneg_left hr.le (by positivity)
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg ht hc]
theorem root_window_nonzero(g:ℝ)(hg:0<g)(μ:Measure ℝ)[IsFiniteMeasure μ](hs:Stieltjes g μ):μ (Ioi 0)≠0:=by
  have dp:0<d g:=by unfold d;positivity
  let c:=d g
  let A:=‖err g c‖
  let B:=‖err g (-c)‖
  have gap:0<B-A:=by
    have wid:‖err g c‖^2<‖err g (-c)‖^2:=by
      rw [actual_width,actual_width];dsimp [c];nlinarith only [sq_pos_of_pos dp]
    exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp wid)
  obtain ⟨v,hv⟩:=graph_err g (-c)
  let K:=‖v-((-c:ℝ):ℂ) •err g (-c)‖
  let r:=K/(B-A)+1
  have K0:0≤K:=norm_nonneg _
  have hr:0<r:=by dsimp only [r];positivity
  have rK:K/r < B-A:=by
    apply (div_lt_iff₀ hr).mpr
    have b:K/(B-A)<r:=by dsimp [r];linarith
    simpa only [mul_comm] using (div_lt_iff₀ gap).mp b
  obtain ⟨u,hu,mu⟩:=hs c r hr
  obtain ⟨w,hw,mw⟩:=hs (-c) r hr
  have up':r*‖remain r u‖≤A:=width_upper g c r hu
  have lo':B≤r*‖remain r w‖+K/r:=width_lower g (-c) r hr hw hv
  have small:‖remain r u‖<‖remain r w‖:=by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left h hr.le,up',lo',rK]
  have s:‖remain r u‖^2<‖remain r w‖^2:=(sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr small
  change ‖ket []+shiftI r •u‖^2<‖ket []+shiftI r •w‖^2 at s
  rw [root_deficit g c r hr hu,root_deficit g (-c) r hr hw] at s
  have m:(w []).im<(u []).im:=(mul_lt_mul_iff_right₀ hr).mp (by linarith only [s])
  rw [mw,mu] at m
  intro hz
  have nt:∀ᵐ t:ℝ ∂μ,t≤0:=by
    apply ae_iff.mpr;apply measure_mono_null _ hz;intro t ht;exact lt_of_not_ge ht
  apply (not_lt_of_ge _ ) m
  apply integral_mono_ae (poisson_integrable μ c hr) (poisson_integrable μ (-c) hr)
  filter_upwards [nt] with t ht using poisson_order dp.le hr ht
noncomputable def ret(μ:Measure ℝ)(t:ℝ):ℂ:=∫x in Ioi 0,phase t (Real.sqrt x) ∂μ
theorem positive_clock_signal(g:ℝ)(hg:0<g)(μ:Measure ℝ)[IsFiniteMeasure μ](h:Stieltjes g μ):
    ret μ 0≠0 ∧ Tendsto (ret μ) (cocompact ℝ) (𝓝 0):=by
  refine ⟨?_,clock_return_decay g μ h⟩
  have m:0<μ.real (Ioi 0):=ENNReal.toReal_pos (root_window_nonzero g hg μ h) (measure_ne_top _ _)
  have eq:ret μ 0=Complex.ofReal (μ.real (Ioi 0)):=by simp [ret,phase,Complex.real_smul]
  rw [eq];exact Complex.ofReal_ne_zero.mpr m.ne'
#print axioms root_window_nonzero
#print axioms positive_clock_signal
end
end LQG.Canonical.ChangingSpinTree
