import LQG.Phenomenology.QuantumDensityComplexEdge
import LQG.Phenomenology.QuantumDensityCriticalRatio

/-! # Sharp threshold spectral suppression in physical variables
For the actual probability line p(x) of the minimum positive volume,
p(x) log² x → 32 at x↓0, and p(x) log²(1−x) → 32 at x↑1.
Thus the critical value is approached by spectral weight, yet the
edge density vanishes, only logarithmically (not with a power). -/
namespace LQG.Phenomenology.DensityFlux
open LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityInversion
open Real Filter Set
open scoped Topology
noncomputable section

def chord (x:ℝ):ℝ:=4*sqrt (x*(1-x))
def edgeLog (x:ℝ):ℝ:= -Real.log (chord x)

theorem physical_chord {x:ℝ}(hx:0<x)(h1:x<1):
    ‖1-coordinate (x:ℂ)^2‖=chord x:=by
  obtain ⟨hi,hn,_⟩:=coordinate_at_band hx h1
  rw [chord_norm hn (by rw [hi];positivity [mul_pos hx (sub_pos.mpr h1)]),hi,chord];ring

theorem even_chord (x:ℝ):chord (1-x)=chord x:=by unfold chord;congr 2;ring

theorem lower_window:∀ᶠx in 𝓝[>](0:ℝ),x∈Ioo 0 1:=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one:(0:ℝ)<1))] with x hx hx';exact ⟨hx,hx'⟩

theorem chord_to_zero:Tendsto chord (𝓝[>](0:ℝ)) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  have hc:Continuous chord:=by unfold chord;fun_prop
  constructor
  · have h:=hc.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0));simpa [chord] using h
  · filter_upwards [lower_window] with x hx;change 0<4*sqrt (x*(1-x));positivity [mul_pos hx.1 (sub_pos.mpr hx.2)]

theorem universal_soft_edge {ι:Type*}{l:Filter ι}{s:ι→ℝ}(hband:∀ᶠ t in l,s t∈Ioo 0 1)
    (he:Tendsto (fun t=>chord (s t)) l (𝓝[>] 0)):
    Tendsto (fun t=>lineShape (s t)*edgeLog (s t)^2) l (𝓝 8):=by
  let w:=fun t=>coordinate ((s t):ℂ)^2
  have heq:∀ᶠ t in l,radialLog (w t)=edgeLog (s t):=hband.mono (fun t h=>by unfold radialLog w edgeLog;rw [physical_chord h.1 h.2])
  have hL:Tendsto (fun t=>edgeLog (s t)) l atTop:=tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp he)
  have hw:∀ᶠ t in l,‖w t‖≤1 ∧ (w t).re<1:=by
    filter_upwards [hband] with t h;obtain ⟨_,hn,hr⟩:=coordinate_at_band h.1 h.2
    exact ⟨by unfold w;rw [norm_pow,hn,one_pow],hr⟩
  have hnorm:=threshold_denominator hw (hL.congr' (heq.mono (fun _ h=>h.symm)))
  have h:= (tendsto_const_nhds (x:=(8:ℝ))).div ((hnorm.pow 2).const_mul (π^2)) (by positivity [pi_pos])
  rw [show (8:ℝ)/(π^2*(1/π)^2)=8 by field_simp [pi_pos.ne']] at h
  apply h.congr';filter_upwards [hband,heq,hL.eventually_gt_atTop 0] with t ht he' hpos
  have hf:‖boundaryF 0 (w t)‖≠0:=norm_ne_zero_iff.mpr (kernel_nonzero ht.1 ht.2)
  change 8/(π^2*(‖boundaryF 0 (w t)‖/radialLog (w t))^2)=_
  rw [he',strict_line_formula ht.1 ht.2];change _=8/(π^2*‖boundaryF 0 (w t)‖^2)*edgeLog (s t)^2
  field_simp [hpos.ne',hf,pi_pos.ne'] <;> ring

theorem log_in_density_units:Tendsto (fun x=>edgeLog x/(-Real.log x)) (𝓝[>](0:ℝ)) (𝓝 (1/2)):=by
  have hi:Tendsto id (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h1:Tendsto (fun x:ℝ=>1-x) (𝓝[>] 0) (𝓝 1):=by simpa only [id_eq,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub hi
  have hl:=(Real.continuousAt_log one_ne_zero).tendsto.comp h1;rw [Real.log_one] at hl
  have hL:Tendsto (fun x:ℝ=> -Real.log x) (𝓝[>] 0) atTop:=tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have h:=((((tendsto_const_nhds (x:= -Real.log 4)).sub (hl.div_const 2)).div_atTop hL).add (tendsto_const_nhds (x:=(1/2:ℝ))))
  rw [zero_add] at h;apply h.congr'
  filter_upwards [lower_window,hL.eventually_gt_atTop 0] with x hx hp
  have hpos:0<x*(1-x):=mul_pos hx.1 (sub_pos.mpr hx.2)
  change (-Real.log 4-Real.log (1-x)/2)/(-Real.log x)+1/2=edgeLog x/(-Real.log x)
  unfold edgeLog chord;rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hpos).ne',Real.log_sqrt hpos.le,Real.log_mul hx.1.ne' (sub_pos.mpr hx.2).ne']
  field_simp [neg_ne_zero.mp hp.ne'] <;> ring

theorem density_soft_edges:
    Tendsto (fun x:ℝ=>lineShape x*Real.log x^2) (𝓝[>] 0) (𝓝 32) ∧
    Tendsto (fun x:ℝ=>lineShape x*Real.log (1-x)^2) (𝓝[<] 1) (𝓝 32):=by
  have h₀:=universal_soft_edge lower_window chord_to_zero
  have hL:Tendsto edgeLog (𝓝[>](0:ℝ)) atTop:=tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp chord_to_zero)
  have hlog:Tendsto (fun x:ℝ=> -Real.log x) (𝓝[>] 0) atTop:=tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hscale:=log_in_density_units.pow 2
  have htop:Tendsto (fun x:ℝ=>1-x) (𝓝[<] 1) (𝓝[>] 0):=DensityThreshold.one_sub_to_zero
  have hband:∀ᶠx in 𝓝[<](1:ℝ),x∈Ioo 0 1:=by
    filter_upwards [htop.eventually lower_window] with x hx;exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hch:Tendsto chord (𝓝[<](1:ℝ)) (𝓝[>] 0):=by apply (chord_to_zero.comp htop).congr';exact Eventually.of_forall even_chord
  have h₁:=universal_soft_edge hband hch
  constructor
  · have h:=h₀.div hscale (by norm_num);norm_num at h
    apply h.congr';filter_upwards [hL.eventually_gt_atTop 0,hlog.eventually_gt_atTop 0] with x h₁ h₂
    change lineShape x*edgeLog x^2/(edgeLog x/(-Real.log x))^2=_;field_simp [h₁.ne',neg_ne_zero.mp h₂.ne'] <;> ring
  · have h:=h₁.div (hscale.comp htop) (by norm_num);norm_num at h
    apply h.congr'
    filter_upwards [htop.eventually (hL.eventually_gt_atTop 0),htop.eventually (hlog.eventually_gt_atTop 0)] with x h₁ h₂
    change lineShape x*edgeLog x^2/(edgeLog (1-x)/(-Real.log (1-x)))^2=_
    have he:edgeLog (1-x)=edgeLog x:=by unfold edgeLog;rw [even_chord]
    rw [he] at h₁ ⊢;field_simp [h₁.ne',neg_ne_zero.mp h₂.ne'] <;> ring

end
end LQG.Phenomenology.DensityFlux
#print axioms LQG.Phenomenology.DensityFlux.density_soft_edges
