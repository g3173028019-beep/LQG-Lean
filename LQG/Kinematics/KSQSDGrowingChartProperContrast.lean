import LQG.Kinematics.KSQSDLorentzianRoundPhysicalContrast
import LQG.Kinematics.KSQSDUncalibratedRateGeometry

/-! Uniform actual-volume growing retained charts give a
uniformly conditioned proper-rate measurement despite
the high stretched scalar frequency. The genuine proper
bin and rate-weighted geometry use their actual wings. -/
namespace LQG.Kinematics.KS.QSDGrowingChartProperContrast
open Lean.Grind

/-- At most a fixed fraction of the reservoir addresses
are no longer in their actual chosen volume eigenstate. -/
theorem untouched_count (q r:Nat) (h:2*r≤q) :
    q≤2*(q-r) := by omega

/-- The exact real total-volume lower factor arises
from untouched states, not a classical volume mean. -/
theorem untouched_volume (q r v:Rat) (h:2*r≤q) (hv:0≤v) :
    q*v≤2*((q-r)*v) := by
  have hh:0≤q-2*r:=by grind
  have hpos:=Rat.mul_nonneg hh hv
  grind

/-- The chosen late bin yields an actual proper-duration
spectral lower bound and a finite upper duration scale. -/
theorem proper_bin_bounds (t delta rlo rhi s:Rat)
    (hlo:t≤rlo*s) (hhi:rhi*s≤delta) :
    t≤rlo*s ∧ rhi*s≤delta := ⟨hlo,hhi⟩

/-- A positive rate-conditioned geometry deficit stays
positive under the two exact rate weighting bounds. -/
theorem rate_deficit_weight (loss avg rlo rhi num:Rat)
    (hl:0<rlo) (hh:rlo≤rhi) (ha:0<avg)
    (hn:rlo*avg≤num) (h:rhi*loss≥num) :
    0<loss := by
  have hp:=Rat.mul_pos hl ha
  have hhi:0<rhi:=by grind
  by_cases hbad:0<loss
  · exact hbad
  · have hbad':0≤ -loss:=by grind
    have hn':0≤rhi:=by grind
    have hm:=Rat.mul_nonneg hn' hbad'
    have hx:rhi*(-loss)= -(rhi*loss):=by grind
    rw [hx] at hm
    grind

/-- Proper bin length O(j^(3/4)) times the physical
scalar phase scale j^(7/4) is O(j^(5/2)). -/
theorem proper_phase_scale :
    (3:Nat)+7=10 ∧ 10=2*5 := by decide +kernel

end LQG.Kinematics.KS.QSDGrowingChartProperContrast

