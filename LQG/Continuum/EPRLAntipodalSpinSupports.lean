import Init.Grind

namespace LQG.Continuum.EPRLAntipodalSpinSupports

/-! Original 24-spin sixteen-cell ball: scope of ultraviolet sum convergence
and the actual two antipodally paired additive compact face probes. -/
def shellLedger : List (Int×Nat) :=
 [(-16,1),(-10,24),(-5,48),(-4,164),(0,160),(1,384),(2,296),(4,146),
  (5,200),(6,1032),(7,136),(8,240),(9,136),(10,616),(11,88),(13,72),(15,3)]
theorem supportCounts :
 (shellLedger.map Prod.snd).sum=3746 ∧
 ((shellLedger.filter (fun a=>decide (a.1≤0))).map Prod.snd).sum=397 ∧
 768+824=1592 ∧ (24:Nat)-3=21 ∧ 18+48=66 := by decide +kernel

theorem fourPinnedWorst (p n : Int) (h: p = -16 ∨ -10≤p)
    (k : p = -16 → n = 4) (nn:0≤n) : -12≤p+n := by omega

theorem fugacitySum (j k n : Nat) (h:j+k=n) : j≤n ∧ k≤n := by omega

theorem twoPhaseTest (s : Rat) (h:15<s) : 1+2*(12+2:Rat)-2*s < -1 := by grind

end LQG.Continuum.EPRLAntipodalSpinSupports
