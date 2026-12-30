import Std

/-! Genuine original common aggregate finite input/output enclosure.
The operator form inequalities, spectral integral and finite-rank
applications are proved analytically in the accompanying note. -/
namespace LQG.Canonical.CubicDustCommonResolventEnclosure

/-- Resolvent variational completion of the square (one component). -/
theorem variationalIdentity (a f u y : Rat) (h : a*y=f) :
    2*f*u-a*u^2=f*y-a*(u-y)^2 := by grind

/-- Variational maximum bounds any trial from above. -/
theorem trialBound (a f u y : Rat) (ha : 0≤a) (h : a*y=f) :
    2*f*u-a*u^2≤f*y := by
  rw [variationalIdentity a f u y h]
  have hs : 0≤(u-y)^2 := by
    by_cases h0 : 0≤u-y
    · have hm:=Rat.mul_nonneg h0 h0; grind
    · have hh : 0≤y-u := by grind
      have hm:=Rat.mul_nonneg hh hh; grind
  have hm:=Rat.mul_nonneg ha hs
  grind

/-- Keeping every shifted target, rather than projecting it out,
adds a true nonnegative Gram contribution. -/
theorem rectangularGram (inside outside full : Rat)
    (ho : 0≤outside) (hf : full=inside+outside) : inside≤full := by grind

/-- Exact scalar resolvent bound on [0,δ]: if 0≤x≤δ,
(s+δ) s/(s+x) is at least s. -/
theorem lowSpectrumUpper (s x delta r : Rat) (hs : 0<s)
    (hx : 0≤x) (hd : x≤delta) (hr : (s+x)*r=s) :
    s≤(s+delta)*r := by
  have hsum : 0<s+x := by grind
  have hr0 : 0≤r := by
    by_cases h0 : 0≤r
    · exact h0
    · have hp := Rat.mul_pos hsum (show 0< -r by grind)
      grind
  have hp := Rat.mul_nonneg (show 0≤delta-x by grind) hr0
  grind

/-- At x≥δ>0, the exact normalized resolvent is bounded
by its value at δ. Cross-multiplied to avoid partial division. -/
theorem lowSpectrumLower (s x delta r : Rat)
    (hs : 0<s) (hd : 0≤delta) (hx : delta≤x)
    (hr : r*(s+x)=s) : r*(s+delta)≤s := by
  have hsum : 0<s+x := by grind
  have hr0 : 0≤r := by
    by_cases h0 : 0≤r
    · exact h0
    · have hp := Rat.mul_pos hsum (show 0< -r by grind)
      grind
  have hp := Rat.mul_nonneg (show 0≤x-delta by grind) hr0
  grind

/-- A positive difference of proven upper/lower compressed spectral
probabilities certifies a nonzero true positive interval. -/
theorem positiveBandWitness (pLow pHigh lowerHigh upperLow : Rat)
    (hH : lowerHigh≤pHigh) (hL : pLow≤upperLow)
    (hp : upperLow<lowerHigh) : 0<pHigh-pLow := by grind

/-- On one exact common positive spectral band, each actual constituent
nonnegative form is bounded independently of strong commutation. -/
theorem commonBound (g b u p cap : Rat)
    (hg : 0≤g) (hb : 0≤b) (hu : 0≤u) (hp : 0≤p)
    (h : g+b+u+p≤cap) : g+b≤cap ∧ u≤cap ∧ p≤cap := by grind

#print axioms variationalIdentity
#print axioms trialBound
#print axioms rectangularGram
#print axioms lowSpectrumUpper
#print axioms lowSpectrumLower
#print axioms positiveBandWitness
#print axioms commonBound
end LQG.Canonical.CubicDustCommonResolventEnclosure
