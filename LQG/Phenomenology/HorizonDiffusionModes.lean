import LQG.Phenomenology.HorizonDiffusionPacket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Diffusive scaling of each actual Verlinde eigenmode
With K=k+2 and n/K²→τ, the even-step eigenvalue cos(πj/K)^(2n)
has a Gaussian heat-kernel limit. The π² and the absence of a spurious
factor of two follow from the log derivative at one and the sine
half-angle identity, not a postulated Gaussian approximation.
-/
namespace LQG.Phenomenology.Horizon.Diffusion
open LQG.Phenomenology.Horizon Real Filter Set
open scoped Topology
noncomputable section

theorem size_escapes {ι : Type*} {l:Filter ι} {k:ι→ℕ} (hk:Tendsto k l atTop) :
    Tendsto (fun i=>size (k i)) l atTop :=
  (tendsto_natCast_atTop_atTop.comp hk).atTop_add (tendsto_const_nhds (x:=(2:ℝ)))

theorem size_sine {ι : Type*} {l:Filter ι} {k:ι→ℕ} (hk:Tendsto k l atTop) {a:ℝ} (ha:0<a):
    Tendsto (fun i=>size (k i)*sin (a/size (k i))) l (𝓝 a) := by
  have ht:=(size_escapes hk).const_div_atTop a
  have hs: Tendsto (fun i=>sinc (a/size (k i))) l (𝓝 1) :=by
    simpa only [Function.comp_def,sinc_zero] using (continuous_sinc.tendsto 0).comp ht
  simpa only [mul_one] using (hs.const_mul a).congr (fun i=>by
    rw [sinc_of_ne_zero (div_pos ha (size_pos _)).ne'];field_simp [ha.ne',(size_pos _).ne'])

theorem cosine_near_one {ι : Type*} {l:Filter ι} {k:ι→ℕ} (hk:Tendsto k l atTop) {a:ℝ} (ha:0<a):
    Tendsto (fun i=>size (k i)^2*(cos (a/size (k i))-1)) l (𝓝 (-a^2/2)) := by
  have h:=((size_sine hk (half_pos ha)).pow 2).const_mul (-2:ℝ)
  have he (K:ℝ) : K^2*(cos (a/K)-1)= -2*(K*sin ((a/2)/K))^2 :=by
    rw [mul_pow,sin_sq_eq_half_sub,show 2*((a/2)/K)=a/K by ring];ring
  simp_rw [he]
  convert h using 1
  congr 1;ring

theorem log_cosine_edge {ι : Type*} {l:Filter ι} {k:ι→ℕ} (hk:Tendsto k l atTop) {a:ℝ} (ha:0<a):
    Tendsto (fun i=>size (k i)^2*log (cos (a/size (k i)))) l (𝓝 (-a^2/2)) := by
  let θ:=fun i=>a/size (k i)
  let Y:=fun i=>cos (θ i)
  have hθ:Tendsto θ l (𝓝 0):=(size_escapes hk).const_div_atTop a
  have hY:Tendsto Y l (𝓝 1):=by simpa only [Y,Function.comp_def,cos_zero] using (continuous_cos.tendsto 0).comp hθ
  have hn:∀ᶠ i in l,Y i≠1:=by
    filter_upwards [hθ.eventually_lt_const pi_pos] with i hi
    have h0:0<θ i:=div_pos ha (size_pos _)
    have hh:=strictAntiOn_cos (show (0:ℝ)∈Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      (show θ i∈Icc 0 π from ⟨h0.le,hi.le⟩) h0
    simpa only [Y,cos_zero] using hh.ne
  have hpun:Tendsto Y l (𝓝[≠] 1):=tendsto_nhdsWithin_iff.mpr ⟨hY,hn⟩
  have hs:= (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_log (show (1:ℝ)≠0 by norm_num))).comp hpun
  have hq : Tendsto (fun i=>log (Y i)/(Y i-1)) l (𝓝 1):=by
    simpa only [Function.comp_def,slope_def_field,log_one,sub_zero,inv_one] using hs
  have hv:=(cosine_near_one hk ha).mul hq
  rw [mul_one] at hv
  apply hv.congr'
  filter_upwards [hn] with i hi
  change size (k i)^2*(Y i-1)*(log (Y i)/(Y i-1))=size (k i)^2*log (Y i)
  field_simp [sub_ne_zero.mpr hi]

theorem diffusive_mode {ι : Type*} {l:Filter ι} {k n:ι→ℕ} (hk:Tendsto k l atTop)
    {τ:ℝ} (ht:Tendsto (fun i=>(n i:ℝ)/(size (k i))^2) l (𝓝 τ)) (j:ℕ) :
    Tendsto (fun i=>diffMode (k i) (n i) j) l (𝓝 (alpha j^2*exp (-τ*alpha j^2))) := by
  let a:=alpha j
  let K:=fun i=>size (k i)
  let θ:=fun i=>a/K i
  have hθ:Tendsto θ l (𝓝 0):=(size_escapes hk).const_div_atTop a
  have hf : ∀ᶠ i in l, 0<cos (θ i):=by
    have hh : Tendsto (fun i=>cos (θ i)) l (𝓝 1):=by simpa only [Function.comp_def,cos_zero] using (continuous_cos.tendsto 0).comp hθ
    exact hh.eventually_const_lt (by norm_num)
  have hh:= (continuous_exp.tendsto _).comp ((ht.const_mul (2:ℝ)).mul (log_cosine_edge hk (alpha_pos j)))
  have hpow : Tendsto (fun i=>cos (θ i)^(2*n i)) l (𝓝 (exp (-τ*a^2))) :=by
    rw [show -τ*a^2=2*τ*(-(alpha j)^2/2) by dsimp [a];ring]
    apply hh.congr'
    filter_upwards [hf] with i hi
    change exp ((2*((n i:ℝ)/K i^2))*(K i^2*log (cos (θ i))))=_
    rw [show ((2*((n i:ℝ)/K i^2))*(K i^2*log (cos (θ i))))= (↑(2*n i):ℝ)*log (cos (θ i)) by
      push_cast;field_simp [show K i≠0 from (size_pos _).ne'],exp_natCast_mul,exp_log hi]
  have hA:=(size_sine hk (alpha_pos j)).pow 2
  apply (hA.mul hpow).congr'
  filter_upwards [hk.eventually_ge_atTop (2*(j+1))] with i hi
  unfold diffMode leftMode coreMode
  rw [ite_eq_left (by omega),phase_rep]
  change (K i*sin (θ i))^2*cos (θ i)^(2*n i)=_
  rw [mul_pow];ring

end
end LQG.Phenomenology.Horizon.Diffusion

#print axioms LQG.Phenomenology.Horizon.Diffusion.diffusive_mode
