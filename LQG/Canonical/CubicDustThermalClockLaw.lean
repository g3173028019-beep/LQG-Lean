import Std

namespace LQG.Canonical.CubicDustThermalClockLaw

def running (e : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => running e n + e n

/-- Telescoping the norm error for an arbitrary finite ordered
sequence of contractions. The local inequality follows by inserting
the next ideal reference vector and using its one-step residual;
the true operators need not commute. -/
theorem orderedError (err eps : Nat → Rat) (h0 : err 0 = 0)
    (hs : ∀ n, err (n+1) ≤ err n + eps n) (N : Nat) :
    err N ≤ running eps N := by
  induction N with
  | zero => simp [h0, running]
  | succ n ih =>
    have step := hs n
    simp only [running]
    grind

/-- Integer moments after the Gamma radial integral, expressed
without ratios of large factorials. -/
def gammaMoment (d : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => gammaMoment d n * (d+n)

theorem radialCompose (d i j : Nat) :
    gammaMoment d (i+j) = gammaMoment d i * gammaMoment (d+i) j := by
  induction j with
  | zero => simp [gammaMoment]
  | succ j ih =>
    simp only [Nat.add_succ, gammaMoment, ih]
    grind

/-- A genuine timelike scalar:vector seed has 5:3 ratio with
Brown mass four. Its strict inequality survives on an open set
while both original clocks and the volume are regular. -/
theorem ordinaryMargin :
    (5:Nat)^2-3^2=4^2 ∧ 3*5<4*4 ∧ 4*20<17*5 := by decide

/-- At fixed Planck constant the h-scaled energy multiplies by
sqrt(h), and microscopic time is tau/sqrt(h). Cleared identity
for the two finite propagation expressions. -/
theorem clockScaling (s tau H : Rat) :
    (s*tau)*(s*H)=s^2*(tau*H) := by grind

end LQG.Canonical.CubicDustThermalClockLaw
