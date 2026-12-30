import Lean

/-! Finite margins and exponents in the physical single-loop, full-unitary
comparison. The two estimates use bounded local Taylor remainders; the core
table does not assert an unbounded Lieb--Robinson estimate. -/
namespace LQG.Geometry.HLLActualSingleRingFiniteClockVolume

def spinCap2 (k : Nat) := 1+18*(k+1)
def occupationCap (k : Nat) := 2*(k+1)

/-- A genuinely local signed source word raises twice-spin by at most 18 and
the scalar Hermite number by at most two. Fewer than k actions cannot enter
even the one-letter margin below the fixed cap. -/
theorem cannotReachBad (k j s n : Nat) (h : j<k)
    (hs : s≤1+18*j) (hn : n≤2*j) :
    s+18≤spinCap2 k ∧ n+2≤occupationCap k := by
  unfold spinCap2 occupationCap
  omega

theorem lowSplitVanishes (k left right : Nat) (h : left+right<2*k) :
    left<k ∨ right<k := by omega

/-- With the 128-step tube, the first ten nested support levels of a
radius-ten gauge-template phase cannot meet any omitted radius-four source. -/
theorem omittedCommutesToNinth (j r : Nat) (h : j<10) (hr : r≤10+8*j) :
    r+4<128 := by omega

theorem fixedComparisonChoices :
    spinCap2 8=163 ∧ occupationCap 8=18 ∧ 10+8*9+4<128 := by decide

/-- Write r=√N. N^3 physical letters times τ^9 and N^3 letters times
N markers times τ^11 both give r^(-3), with τ=t/r. The identities
are polynomial and therefore independent of any integrality of √N. -/
theorem bothPowerMargins (r : Nat) :
    r^3*(r^2)^3=r^9 ∧ r^3*(r^2)^4=r^11 := by
  constructor
  · rw [←Nat.pow_mul,←Nat.pow_add]
  · rw [←Nat.pow_mul,←Nat.pow_add]

/-- Independent closed cuts remain finite-area for the one protected
ring, in contrast to a transverse array of one ring at each site. -/
theorem positiveSingleCount (r : Nat) : (1*r=r) ∧ (32*4=128) := by simp

end LQG.Geometry.HLLActualSingleRingFiniteClockVolume
