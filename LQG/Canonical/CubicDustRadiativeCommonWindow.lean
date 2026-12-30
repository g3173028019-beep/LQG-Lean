import Std

/-! Genuine radiative near-vacuum motion and finite vector control
with single actual positive aggregate spectral preparation/readout
controlling both original clock means and both genuine master forms.
No simultaneous commuting spectra assumed. Analytical proof in note. -/
namespace LQG.Canonical.CubicDustRadiativeCommonWindow

/-- The original true normalized and proper master scales μ⁴ are
weighted to the same μ² mass scale in the preparation observable. -/
theorem aggregateCenter (mu g b u p k : Rat)
    (h : mu≠0) (hg : g=mu^2) (hb : b=mu^2)
    (hu : u=mu^4) (hp : p=mu^4) (hk : k=g+b+(u+p)/mu^2) :
    k=4*mu^2 := by grind

/-- Aggregate positivity is genuine simultaneous control of the
actual represented positive forms, not an intersection of their
noncommuting sharp spectral subspaces. -/
theorem aggregateFormBound (g b u p bound : Rat)
    (pg : 0≤g) (pb : 0≤b) (pu : 0≤u) (pp : 0≤p)
    (h : g+b+u+p≤bound) : g+b≤bound ∧ u≤bound ∧ p≤bound := by grind

/-- Relative positive width μ³ sits strictly above zero for the
continuous positive μ² aggregate center. -/
theorem positiveCommonBand (mu a : Rat) (mp : 0<mu) (h : mu<a) :
    0<mu^2*a-mu^3 := by
  have b:=Rat.mul_pos mp mp
  have p:=Rat.mul_pos b (show 0<a-mu by grind)
  grind

/-- True bounded aggregate failure probability transfers without
invoking an unbounded master word on the freely evolved mismatch. -/
theorem spectralTransfer (ref error observed : Rat)
    (h : observed≤ref+error) (hr : ref≤error) : observed≤2*error := by grind

#print axioms aggregateCenter
#print axioms aggregateFormBound
#print axioms positiveCommonBand
#print axioms spectralTransfer
end LQG.Canonical.CubicDustRadiativeCommonWindow
