import LQG.Phenomenology.ShellDustAsymptotics

/-! # Observable expansion rate of the conserved dust branch
Here r=x/R. For the repaired dust profile, x³H² / log(x/R) tends
to R (=x₀), not the finite constant of a pure dust FLRW solution
and not a radiation tail. This is an asymptotic of the effective
junction model, with x/R→∞; no quantization of the shell is asserted. -/
namespace LQG.Phenomenology.ShellJunction
open Real Filter
open scoped Topology
noncomputable section

def yRad (r:ℝ):ℝ:=sqrt (1-1/r)

theorem y_at_infty:Tendsto yRad atTop (𝓝 1):=by
  unfold yRad;simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r:ℝ=>1/r) atTop (𝓝 0))).sqrt

theorem corrected_log_split {r:ℝ} (hr:1<r):
   log (logArg false r)=(log r)/2+log (1+yRad r):=by
  have hr0:0<r:=by linarith
  have h0:0≤1-1/r:=by have:= (div_lt_one hr0).mpr hr;linarith
  have hs:sqrt (r-1)=sqrt r*yRad r:=by
    unfold yRad;rw [←sqrt_mul hr0.le];congr 1;field_simp
  unfold logArg;change log (sqrt (r-1)+sqrt r)=_
  rw [hs,show sqrt r*yRad r+sqrt r=sqrt r*(1+yRad r) by ring,
      Real.log_mul (sqrt_pos.mpr hr0).ne' (by have:=sqrt_nonneg (1-1/r);unfold yRad;linarith),Real.log_sqrt hr0.le]

theorem logarithmic_density (C:ℝ):Tendsto (fun r:ℝ=>r*scaledDust false C r/log r)
    atTop (𝓝 (1/2)):=by
  have hl:Tendsto (fun r:ℝ=>log (1+yRad r)) atTop (𝓝 (log 2)):=by
    convert (y_at_infty.const_add 1).log (by norm_num) using 2;norm_num
  have hc:=((tendsto_const_nhds (x:=C)).add hl).div_atTop Real.tendsto_log_atTop
  have h0:=(tendsto_const_nhds (x:=(-1:ℝ))).div_atTop Real.tendsto_log_atTop
  have h:=h0.add (y_at_infty.mul (hc.const_add (1/2:ℝ)))
  simp only [add_zero,one_mul,zero_add] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have hn:(0:ℝ)<r:=by linarith
  have hl':0<log r:=Real.log_pos hr
  unfold scaledDust;rw [corrected_log_split hr];unfold yRad;field_simp;ring

/-- Squared matching equation (24), with the sign condition imposed
separately when selecting a physical branch; z=4πxσ. -/
def expansionSquared (M R x z:ℝ):ℝ:=
   (R+M)/x^3-M*R/x^4+(2*z+z^2)/x^2

theorem expansion_from_junction (M R x u σ:ℝ) (hx:0<x) (h:positiveRoot M R x u σ):
    (u/x)^2 = expansionSquared M R x (4*π*x*σ):=by
  have he:=((oriented_friedmann_iff ..).mp h).2
  rw [div_pow,he];unfold shellAlpha lapse radialFactor expansionSquared;field_simp;ring

theorem dust_expansion_limit (M R C:ℝ) (hR:0<R):
    Tendsto (fun r:ℝ=>(R*r)^3*expansionSquared M R (R*r) (scaledDust false C r)/log r) atTop (𝓝 R):=by
  let z:=scaledDust false C
  have hZ:=dust_decay false C
  have hR1:=(tendsto_const_nhds (x:=R+M)).div_atTop Real.tendsto_log_atTop
  have hx:Tendsto (fun r:ℝ=>M/r/log r) atTop (𝓝 0):=(tendsto_const_nhds.div_atTop tendsto_id).div_atTop Real.tendsto_log_atTop
  have h:=((hR1.sub hx).add (((logarithmic_density C).mul (hZ.const_add 2)).const_mul R))
  norm_num at h;apply h.congr';filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  unfold expansionSquared;have hr0:0<r:=by linarith
  have hl:0<log r:=Real.log_pos hr
  field_simp

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.dust_expansion_limit
