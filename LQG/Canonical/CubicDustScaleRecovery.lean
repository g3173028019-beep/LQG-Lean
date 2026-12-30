import Std

namespace LQG.Canonical.CubicDustScaleRecovery

/-- A three-readout inversion for unoriented cosines. Each cosine
allows either oriented phase. Two scales agree on the same branch and
their actual phase pair is separating for irrationally related scales.
This abstract form applies directly to real phases, not just a grid. -/
theorem threeUnoriented {X Y : Type} (reverse : X → X) (a b c : X → Y)
    (ab : ∀ x y, a x=a y → b x=b y → x=y)
    (ac : ∀ x y, a x=a y → c x=c y → x=y)
    (bc : ∀ x y, b x=b y → c x=c y → x=y)
    (x y : X) (ha : a x=a y ∨ a x=a (reverse y))
    (hb : b x=b y ∨ b x=b (reverse y)) (hc : c x=c y ∨ c x=c (reverse y)) :
    x=y ∨ x=reverse y := by
  rcases ha with h1|h1 <;> rcases hb with h2|h2 <;> rcases hc with h3|h3
  · exact Or.inl (ab _ _ h1 h2)
  · exact Or.inl (ab _ _ h1 h2)
  · exact Or.inl (ac _ _ h1 h3)
  · exact Or.inr (bc _ _ h2 h3)
  · exact Or.inl (bc _ _ h2 h3)
  · exact Or.inr (ac _ _ h1 h3)
  · exact Or.inr (ab _ _ h1 h2)
  · exact Or.inr (ab _ _ h1 h2)

/-- Every signed face axis is a product of the signs of the two
perpendicular sinc factors. The effective triad stays right handed. -/
theorem signedFrame (a b c : Rat) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) :
    (b*c)*(c*a)*(a*b)=1 ∧ (c*a)*(a*b)=b*c := by
  constructor
  · calc
      _=a^2*b^2*c^2 := by grind
      _=_ := by rw [ha,hb,hc]; grind
  · calc
      _=a^2*(b*c) := by grind
      _=_ := by rw [ha]; grind

/-- The same-axis transport reading uses unit flux directions at the
source AND the target: signs cancel for cosines but not cross sine. -/
theorem endpointSigns (sy sz co si : Rat) (hy : sy^2=1) (hz : sz^2=1) :
    sy*(sy*co)=co ∧ (sy*sz)*(sz*(sy*si))=si := by grind

/-- Once the phase factors have been measured rather than assumed
principal, three oriented face areas recover each marked length. -/
theorem metricInversion (x y z : Rat) (hy : y≠0) (hz : z≠0) :
    ((z*x)*(x*y))/(y*z)=x^2 := by grind

end LQG.Canonical.CubicDustScaleRecovery
