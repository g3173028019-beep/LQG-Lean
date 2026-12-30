import LQG.Canonical.ChangingSpinWallCavity
/-! The Möbius wall denominator cannot have resonances close to the
center c=(16d₁-d₂)/15 if the original infinite cone obeys the uniform
spine disk b|m₁|≤1. This disk is a hypothesis here, *not* an estimate for
finite cutoffs near the real axis (finite sections have poles). -/
namespace LQG.Canonical.WallTransfer
open Lean.Grind Std ConeHP
variable {R K:Type} [Field R] [CommRing K] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem denom_bound (B:Magnitude K R)(norm15:B.norm 15=15)(norm16:B.norm 16=16)
    (b r:R)(t m:K)(bpos:0≤b)(disk:b*B.norm m≤1)(window:B.norm t≤r):
    16*b-15*r ≤ b*B.norm (16-15*t*m) :=by
  have posr:=Std.le_trans (B.nn t) window
  have tr:=B.triangle (16-15*t*m) (15*t*m)
  rw [show (16-15*t*m)+(15*t*m)=16 by grind,norm16,B.product,B.product,norm15] at tr
  have mpos:=B.nn m
  have u:=OrderedRing.mul_le_mul_of_nonneg_right window mpos
  have ub:=OrderedRing.mul_le_mul_of_nonneg_left u bpos
  have v:=OrderedRing.mul_le_mul_of_nonneg_right disk posr
  have lower:=OrderedRing.mul_le_mul_of_nonneg_left tr bpos
  grind

theorem no_pole (B:Magnitude K R)(norm0:B.norm 0=0)(norm15:B.norm 15=15)(norm16:B.norm 16=16)
    (b r:R)(t m:K)(bpos:0≤b)(disk:b*B.norm m≤1)(window:B.norm t≤r)(small:15*r<16*b):
    16-15*t*m≠0:=by
  have e:=denom_bound B norm15 norm16 b r t m bpos disk window
  intro h;rw [h,norm0] at e;grind

/-- Quantitative local bound on the spin-one root transform. It is
uniform in positive regulator y provided |z-c| stays inside the disk. -/
theorem local_bound (B:Magnitude K R)(norm15:B.norm 15=15)(norm16:B.norm 16=16)
    (b r:R)(t m k:K)(bpos:0≤b)(disk:b*B.norm m≤1)(window:B.norm t≤r)
    (wall:(16-15*t*m)*k=m):
    (16*b-15*r)*B.norm k≤1:=by
  have d:=denom_bound B norm15 norm16 b r t m bpos disk window
  have bound:=OrderedRing.mul_le_mul_of_nonneg_right d (B.nn k)
  have eq:=congrArg B.norm wall
  rw [B.product] at eq
  have mul:=congrArg (fun t:R=>b*t) eq
  grind

theorem center_value (u v:K)(wall:(16-15*0*u)*v=u):16*v=u:=by grind
#print axioms denom_bound
#print axioms no_pole
#print axioms local_bound
end LQG.Canonical.WallTransfer
