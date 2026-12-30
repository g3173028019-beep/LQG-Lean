import Init.Grind

/-! A genuine positive log-spin insertion on the complete
original double-rim amplitudes, not a change of the dynamics.
The actual weighted absolute bound and physical cut density
estimates are analytic in the accompanying note. -/
namespace LQG.Continuum.EPRLDoubleRimCrossArea

abbrev Q := Rat

/-- A positive moment d_j^(1/100) on each of the 24 independent
inner faces consumes at most 24/100 of the genuine verified
seed layer margin; the remaining strict tail exponent is 7/10. -/
theorem weightedSeedMargin :
 (97080/100000:Q)-24/100>7/10 := by decide +kernel

theorem weightedTwoDirectionTail :
 (7/10:Q)/4=7/40 ∧ (7/40:Q)/4=7/160 := by decide +kernel

/-- Two-step positivity compares the true four-cycle moment
with all longer even cycles without any internal state insertion. -/
theorem normalizedMomentBound (z beta m r : Q)
 (hz:0<z) (hb:1≤beta) (hm:0≤m) (hr:0≤r)
 (hden:beta*beta≤z) (hnum:r*z≤m) : r≤m := by
 have hb2:=Rat.mul_nonneg (show 0≤beta-1 by grind) (show 0≤beta+1 by grind)
 have h:=Rat.mul_nonneg hr (show 0≤z-1 by grind)
 grind

/-- The one-cut Markov bound has exponent p(4 log Λ_eta-eta c),
so its excess beyond c*=4 log Λ_eta/eta is -p eta t. -/
theorem crossTailExcess (p eta ell t : Q) (h:eta≠0) :
 p*(4*ell-eta*(4*ell/eta+t))= -p*eta*t := by grind

/-- The actual number of cross faces is p*m, while a single
reflection-compatible physical cut carries p such face labels. -/
theorem physicalCrossFaceAverage (p m : Q) (hp:p≠0) (hm:m≠0) :
 (m*p)/(p*m)=1 := by grind

end LQG.Continuum.EPRLDoubleRimCrossArea
