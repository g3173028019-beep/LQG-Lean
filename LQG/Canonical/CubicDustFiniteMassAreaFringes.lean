import Std

/-!
Exact central clover and interferometer arithmetic for the finite-mass,
fixed microscopic Planck HLL experiment. The fourth-root quasimodes,
strong proper-time estimates and limiting area measures are analytical.
-/
namespace LQG.Canonical.CubicDustFiniteMassAreaFringes

/-- The y and z pulses have this common four-plane material weight. -/
def pulse (j : Nat) : Int := if j%4 < 2 then 1 else -1

def centralClover (j : Nat) : Int := pulse (j+1)-pulse (j+3)

private theorem nextPeriod (j : Nat) :
    centralClover (j+4)=centralClover j := by
  unfold centralClover pulse
  have h1 : (j+4+1)%4=(j+1)%4 := by omega
  have h2 : (j+4+3)%4=(j+3)%4 := by omega
  rw [h1,h2]

/-- No cell is marginal or left out in the ordinary timelike two-branch trial. -/
theorem allCellAmplitudes (j : Nat) : centralClover j * centralClover j=4 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hl : j<4
    · have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases hc with h|h|h|h <;> subst j <;> decide
    · obtain ⟨k,hk⟩ : ∃k:Nat, j=k+4 := ⟨j-4,by omega⟩
      rw [hk,nextPeriod]
      exact ih k (by omega)

theorem balancedFour : (List.map centralClover [0,1,2,3]).sum=0 := by decide

/-- No negative radical or absolute-value extension is needed to create
the second positive-energy line. -/
theorem timelikeMassPair (e : Rat) :
    (13*e)*(13*e)-(5*e)*(5*e)=(12*e)*(12*e) := by grind

theorem secondShiftIsDifferent (e : Rat) (h : 0<e) :
    (13*e)*(13*e)-(10*e)*(10*e)<(12*e)*(12*e) := by
  have hp := Lean.Grind.OrderedRing.mul_pos h h
  grind

/-- In the small parameter r with ε=r^12, a central ordinary radicand is
of order r^12. If each constituent is O(r^6) and its uncertainty O(r^7),
the fourth-order polynomial has residual O(r^25), not merely O(r^24).
This identity is a scalar illustration; noncommuting operator insertions
are controlled by the microlocal seminorm bound in the proof note. -/
theorem fourthError (x d : Rat) :
    (x+d)^4-x^4 = 4*x^3*d+6*x^2*d^2+4*x*d^3+d^4 := by grind

/-- If H is symmetric, these remainders arise by moving H across the
inner product. Gap*overlap is bounded by the two genuine residuals. -/
theorem separatedLines (gap overlap ra rb a b : Rat)
    (hr : -ra ≤ a ∧ a ≤ ra) (hs : -rb ≤ b ∧ b ≤ rb)
    (hid : gap*overlap = a-b) :
    -(ra+rb) ≤ gap*overlap ∧ gap*overlap ≤ ra+rb := by grind

/-- Limiting single-arm area translations are mutually orthogonal. Then
on a superposition of two neighboring arms only harmonics ±1 survive. -/
def kr (q : Int) : Rat := if q=0 then 1 else 0

def doubleArmRealMoment (z : Rat) (n : Int) : Rat :=
  kr n + z*(kr (n-1)+kr (n+1))/2

theorem fringeMoments (z : Rat) :
    doubleArmRealMoment z 0=1 ∧ doubleArmRealMoment z 1=z/2 ∧
    doubleArmRealMoment z (-1)=z/2 := by
  simp [doubleArmRealMoment,kr] <;> grind

theorem noHigherFringe (z : Rat) (n : Int) (hn : n < -1 ∨ 1<n) :
    doubleArmRealMoment z n=0 := by
  have ha : n≠0 := by omega
  have hb : n-1≠0 := by omega
  have hc : n+1≠0 := by omega
  simp [doubleArmRealMoment,kr,ha,hb,hc] <;> grind

/-- Two equally weighted components carrying phases whose dot product is c
have the following fidelity. At half a relative cycle it vanishes. -/
theorem fringeFidelity (c s : Rat) (one : c*c+s*s=1) :
    (1+c)*(1+c)+s*s=2*(1+c) := by grind

end LQG.Canonical.CubicDustFiniteMassAreaFringes
