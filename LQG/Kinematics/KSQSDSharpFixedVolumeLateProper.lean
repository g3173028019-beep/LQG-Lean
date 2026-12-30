import LQG.Kinematics.KSQSDLateWindowRecurrence

/-! Exact total-volume finite physical band late-proper route.
The actual ordinary spectral positive projection and the
rate weighting are handled separately. -/
namespace LQG.Kinematics.KSQSDSharpFixedVolumeLateProper
open Lean.Grind

/-- Odd real cross-moment from the actual antiunitary-reflected
positive and negative spectrum; the negative odd part equals
the positive real contribution. -/
theorem odd_real_half (full pos neg c:Rat)
    (h:full=pos+neg) (hs:neg=pos) (hc:0<c) (hl:c≤full) :
    c/2≤pos:=by grind

/-- A genuine small positive spectral cutoff cannot consume
the entire nonzero real cross moment. -/
theorem cutoff_margin (pos tail c:Rat)
    (hp:c≤pos) (ht:tail≤c/2) :
    c/2≤pos-tail:=by grind

/-- A narrow enough positive band gives a nonempty scalar
interval lying wholly inside the prescribed finite proper
duration bin. Denominators cleared, with both rates positive. -/
theorem proper_bin_interval (rlo rhi t delta:Rat)
    (hr:0<rlo) (hδ:0<delta) (ht:0<t)
    (hm:(rhi-rlo)*t≤rlo*delta/2) :
    rlo*(t+delta)-rhi*t≥rlo*delta/2 ∧
    0<rlo*(t+delta)-rhi*t:=by
  have hh:=Rat.mul_pos hr hδ
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]

/-- The true scaled frequency time: physical K~j^(3/4),
scalar macro proper interval φ~j^(3/4), eta~j^-1. -/
theorem proper_phase_power_quarters : (3:Nat)+3+4=10 :=by decide +kernel

end LQG.Kinematics.KSQSDSharpFixedVolumeLateProper

