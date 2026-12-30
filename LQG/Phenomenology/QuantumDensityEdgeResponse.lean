import LQG.Phenomenology.QuantumDensityCriticalRatio
import LQG.Phenomenology.QuantumDensityThresholdMeasure

/-! # Two measured critical responses
At E₋=−(1−r)²/(4r), E₊=1+(1−r)²/(4r), the actual resolvents
seen in |4λ⟩ are opposite. They tend to ∓8, with equal first
logarithmic corrections of magnitude 16/log(1/(1−r²)).
The lattice coordinate r and dimensionless density energy are not
interchanged; these formulas are for the exterior resolvent. -/
namespace LQG.Phenomenology.DensityThreshold
open LQG.Phenomenology.DensityMeasure LQG.Phenomenology.DensityWeyl LQG.Phenomenology.QuantumDensity
open Complex Real Filter Set
open scoped Topology
noncomputable section

def lowerResponse (r:ℝ):ℝ:=(siteResponse ((-clearance r:ℝ):ℂ)).re
def upperResponse (r:ℝ):ℝ:=(siteResponse ((1+clearance r:ℝ):ℂ)).re

theorem real_exterior_value {r:ℝ}(h0:r≠0)(h1:|r|<1)(h:energy (r:ℂ)∈resolventSet ℂ dimensionlessDensity):
    (siteResponse (energy (r:ℂ))).re= -8*r*ratio (r^2):=by
  have hc:(r:ℂ)≠0:=by exact_mod_cast h0
  have hr:=resolvent_site hc (by simpa using h1) h
  change siteResponse (energy (r:ℂ))=_ at hr
  rw [hr,←Complex.ofReal_pow,exterior_expand,exterior_expand]
  have hh:(-8*(r:ℂ)*↑(realExpansion 1 (r^2))/↑(realExpansion 0 (r^2)):ℂ)=((-8*r*ratio (r^2):ℝ):ℂ):=by unfold ratio;push_cast;ring
  rw [hh,Complex.ofReal_re]

theorem response_pair {r:ℝ}(hr:0<r)(h1:r<1):
    lowerResponse r= -8*r*ratio (r^2) ∧ upperResponse r=8*r*ratio (r^2):=by
  let e:=clearance r
  have he:0<e:=div_pos (sq_pos_of_pos (sub_pos.mpr h1)) (by positivity)
  have hneg (s:SpectralPoints):-e<(s:ℝ):=(neg_lt_zero.mpr he).trans_le (spectral_interval s).1
  have hpos (s:SpectralPoints):(s:ℝ)<1+e:=(spectral_interval s).2.trans_lt (by linarith)
  have E1:energy (r:ℂ)=((-e:ℝ):ℂ):=by unfold energy joukowski e clearance;push_cast;field_simp;ring
  have E2:energy ((-r:ℝ):ℂ)=((1+e:ℝ):ℂ):=by unfold energy joukowski e clearance;push_cast;field_simp;ring
  have hR1:=real_outside_resolvent (-e) (fun s=>(hneg s).ne)
  have hR2:=real_outside_resolvent (1+e) (fun s=>(hpos s).ne')
  have hg₁:=real_exterior_value hr.ne' (by simpa [abs_of_pos hr] using h1) (by rwa [E1])
  have hg₂:=real_exterior_value (neg_ne_zero.mpr hr.ne') (by simpa [abs_of_pos hr] using h1) (by rwa [E2])
  rw [E1] at hg₁;rw [E2] at hg₂
  exact ⟨hg₁,by simpa [upperResponse,e] using hg₂⟩

theorem square_to_edge:Tendsto (fun r:ℝ=>r^2) (𝓝[<] 1) (𝓝[<] 1):=by
  have hi:Tendsto id (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · simpa [id_def] using hi.pow 2
  · filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with r hr h1
    change r^2<1;exact pow_lt_one₀ hr.le h1 (by decide)

theorem pair_limits:Tendsto lowerResponse (𝓝[<] 1) (𝓝 (-8)) ∧ Tendsto upperResponse (𝓝[<] 1) (𝓝 8):=by
  have hi:Tendsto id (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h:=ratio_limit.comp square_to_edge
  have hx:∀ᶠ r in 𝓝[<](1:ℝ),lowerResponse r= -8*r*ratio (r^2) ∧ upperResponse r=8*r*ratio (r^2):=by
    filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with r hr h1;exact response_pair hr h1
  constructor
  · simpa using (((hi.const_mul (-8)).mul h).congr' (hx.mono (fun _ hh=>hh.1.symm)))
  · simpa using (((hi.const_mul 8).mul h).congr' (hx.mono (fun _ hh=>hh.2.symm)))

theorem pair_first_log:
    Tendsto (fun r:ℝ=>logScale (r^2)*(8+lowerResponse r)) (𝓝[<] 1) (𝓝 16) ∧
    Tendsto (fun r:ℝ=>logScale (r^2)*(8-upperResponse r)) (𝓝[<] 1) (𝓝 16):=by
  have hi:Tendsto id (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h0:Tendsto (fun r:ℝ=>(1-r)*logScale (r^2)) (𝓝[<] 1) (𝓝 0):=by
    have h:=(log_edge_factor.comp square_to_edge).div (hi.const_add 1) (by norm_num:1+(1:ℝ)≠0)
    rw [zero_div] at h;apply h.congr'
    filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one)] with r hr
    change 0<r at hr
    change (1-r^2)*logScale (r^2)/(1+r)=(1-r)*logScale (r^2);field_simp [show 1+r≠0 by positivity];ring
  have hm:=((h0.add (hi.mul (ratio_correction.comp square_to_edge))).const_mul 8)
  norm_num at hm
  have hv:∀ᶠ r in 𝓝[<](1:ℝ),lowerResponse r= -8*r*ratio (r^2) ∧ upperResponse r=8*r*ratio (r^2):=by
    filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with r hr h1;exact response_pair hr h1
  constructor
  · apply hm.congr';filter_upwards [hv] with r hh;rw [hh.1];ring
  · apply hm.congr';filter_upwards [hv] with r hh;rw [hh.2];ring

end
end LQG.Phenomenology.DensityThreshold
#print axioms LQG.Phenomenology.DensityThreshold.pair_limits
#print axioms LQG.Phenomenology.DensityThreshold.pair_first_log
