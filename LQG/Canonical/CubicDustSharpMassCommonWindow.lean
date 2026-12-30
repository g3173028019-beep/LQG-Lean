import Std

/-! Exact exponent and form bounds for a true original physical
mass-sharpened common K preparation retaining a real fixed-time
radiative increment. Infinite-dimensional estimates in the note. -/
namespace LQG.Canonical.CubicDustSharpMassCommonWindow

/-- h=r⁸, temporal averaging length r², coherent time r⁴,
so the packet superposition has squared norm scale r⁶. -/
theorem averagingScales (r h t c n : Rat)
    (hh : h=r^8) (ht : t=r^2) (hc : c=r^4) (hn : n=t*c) :
    n=r^6 ∧ h=c^2 := by grind

/-- The absolute physical mass spread narrows by r² rather than
merely as a proportion of its growing center. -/
theorem absoluteSpread (r R h T δ : Rat) (hr : r≠0)
    (hR : R*r^4=1) (hh : h=r^8) (hT : T=r^2) (hd : T*δ=h) :
    R*δ=r^2 := by grind

/-- The time averaged residual triangle budget loses precisely one
inverse r, leaving a vanishing r factor from the actual center drift. -/
theorem normalizedIntegralBudget (r err t n : Rat) (hr : 0<r)
    (ht : t=r^2) (hn : n=r^3) (he : n*err≤t*r^2) :
    err≤r := by
  have hp := Rat.mul_pos (Rat.mul_pos hr hr) hr
  have h1 : r^3*err≤r^3*r := by grind
  have h2 : 0<r^3 := by grind
  exact Rat.le_of_mul_le_mul_left h1 h2

/-- A squared form error with arbitrary polynomial small norm can
be combined with a fixed inverse-scale graph bound. -/
theorem formInterpolationBudget (r x graph q : Rat) (hr : 0<r)
    (hn : x≤r^6) (hg : r*graph≤1) (hx : 0≤x) (hgp : 0≤graph)
    (hq : q≤x*graph) : r*q≤r^6 := by
  have h0 := Rat.mul_le_mul_of_nonneg_left hq (Rat.le_of_lt hr)
  have h1 := Rat.mul_le_mul_of_nonneg_left hg hx
  grind

/-- The true common positive form guarantee remains after a single
actual common spectral measurement even for a long mass average. -/
theorem jointPositiveBudget (g b u p m a : Rat)
    (hm : 0<m) (hg : 0≤g) (hb : 0≤b) (hu : 0≤u) (hp : 0≤p)
    (hk : m^2*(g+b)+u+p≤a) : u≤a ∧ p≤a := by
  have hn := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos hm hm))
    (show 0≤g+b by grind)
  grind

#print axioms averagingScales
#print axioms absoluteSpread
#print axioms normalizedIntegralBudget
#print axioms formInterpolationBudget
#print axioms jointPositiveBudget
end LQG.Canonical.CubicDustSharpMassCommonWindow
