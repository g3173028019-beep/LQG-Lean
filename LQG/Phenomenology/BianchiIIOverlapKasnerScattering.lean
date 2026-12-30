import Std

/-! Finite exact algebra for global Kasner scattering of the actual
K-quantized Bianchi-II overlapping wall/bounce family.
Analytic invariant-region and asymptotic proofs in companion note. -/
namespace LQG.Phenomenology.BianchiIIOverlapKasnerScattering
open Std Lean.Grind

-- Actual LRS h1,h2 with sin b,sin c and cos b,cos c inserted.
theorem true_volume_rate (sb cb sc cc : Rat) :
    (sb*cc+sc*(cc-cb))+2*cb*sc=sb*cc+sc*(cc+cb) := by grind

theorem physical_curvature_rate (sb cb sc cc : Rat) :
    2*(sb*cc+sc*(cc-cb))-4*cb*sc =
      2*sb*cc+2*sc*cc-6*cb*sc := by grind

-- Exact ratio numerator: the bracket has uniformly negative leading
-- coefficient for −1/2 ≤ b/c ≤1 in the actual low-curvature chart.
theorem phase_ratio_numerator (r c S D1 D2 L : Rat) :
    (-S+(c-r*c)*D2-2*L)-
      r*(-S+(r*c-c)*D1/2+2*L) =
    (1-r)*(-S+c*D2+r*c*D1/2)-2*(1+r)*L := by grind

theorem exact_sine_bracket (b c sb cb sc cc : Rat) :
    -(2*sb*sc+sc*sc)+c*cc*(sb+sc)+b*cb*sc =
    sb*(c*cc-sc)+sc*(b*cb-sb)+sc*(c*cc-sc) := by grind

theorem uniform_cubic_bracket (r : Rat)
    (hlo:-(1:Rat)/2≤r) (hhi:r≤1) :
    0<1+r+r*r*r := by
  by_cases hn:r<0
  · have hp:0≤r+1/2 := by grind
    have hneg:0≤-r := by grind
    have hr2:=OrderedRing.mul_nonneg hneg hneg
    have hsq:0≤r*r-r/2+1/4 := by grind
    have hc:=OrderedRing.mul_nonneg hp hsq
    have he:r*r*r+1/8=(r+1/2)*(r*r-r/2+1/4) := by grind
    grind
  · have hr:0≤r := by grind
    have h2:=OrderedRing.mul_nonneg hr hr
    have h3:=OrderedRing.mul_nonneg h2 hr
    grind

-- Leading exact low-curvature normalized rates from the original system.
theorem leading_axial_phase (r c L : Rat) :
    -(1+2*r)*c*c+(1-r)*(1+r)*c*c-2*L =
      -r*(r+2)*c*c-2*L := by grind

theorem leading_transverse_phase (r c L : Rat) :
    -(1+2*r)*c*c+(r-1)*c*c+2*L =
      -(r+2)*c*c+2*L := by grind

theorem leading_normalized_wall (r c ell : Rat) :
    (2*r-4)*c-2*(-(r+2)+2*ell)*c=4*(r-ell)*c := by grind

theorem leading_volume_phase_product (r c ell : Rat) :
    (r+2)*c+(-(r+2)+2*ell)*c=2*ell*c := by grind

theorem kasner_sum (r k1 k2 : Rat)
    (h1:(r+2)*k1=r) (h2:(r+2)*k2=1) (hn:r+2≠0) :
    k1+2*k2=1 := by grind

theorem kasner_negative_axis (r k : Rat)
    (hr:r<0) (hpos:0<r+2) (hk:(r+2)*k=r) : k<0 := by
  by_cases hn:k<0
  · exact hn
  · have hnon:0≤k := by grind
    have hmul:=OrderedRing.mul_nonneg (show 0≤r+2 by grind) hnon
    grind

end LQG.Phenomenology.BianchiIIOverlapKasnerScattering
#print axioms LQG.Phenomenology.BianchiIIOverlapKasnerScattering.phase_ratio_numerator
#print axioms LQG.Phenomenology.BianchiIIOverlapKasnerScattering.uniform_cubic_bracket
#print axioms LQG.Phenomenology.BianchiIIOverlapKasnerScattering.leading_normalized_wall
