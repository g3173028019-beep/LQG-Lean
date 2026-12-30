import Init.Grind

namespace LQG.Continuum.EPRLFixedDeficitSuppression

/-! Scalar transversality and algebraic scale inequalities used after the
true normal Hessian is inverted, not an asserted complex-contour rate. -/
theorem imaginarySeparation (d t : Rat) (hd : 0<d) (ht : 0<t) :
 0<d*t := Rat.mul_pos hd ht

theorem powerMargin (a e : Rat) (h : a≤1/2-e) : 2*e≤1-2*a := by grind

theorem nonstationaryScale (lam k l : Rat) (h : lam*k^2=l) (hl : 0<l) : lam*k^2≠0 := by grind

theorem strictlyNonreciprocal (g k p : Rat) (pos : 0<g*k) (small : g*k<p)
  (n : Int) (hn : 1≤n) (_pp : 0<p) : g*k ≠ (n:Rat)*p := by
 have hq : (1:Rat)≤(n:Rat) := by exact_mod_cast hn
 have h := Rat.mul_nonneg (show 0≤(n:Rat)-1 by grind) (show 0≤p by grind)
 grind
end LQG.Continuum.EPRLFixedDeficitSuppression
