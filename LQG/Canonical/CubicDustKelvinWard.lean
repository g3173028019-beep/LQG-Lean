import LQG.Canonical.CubicDustClockCochain

namespace LQG.Canonical.CubicDustKelvinWard
open CubicDustClockCochain

/-- Multiplying an exact clock synchronization coboundary by a
nonconstant window leaves only a boundary flux in a closed grid. -/
theorem weightedDivergence {V : Type} (s : Trans V) (p f : V → Rat)
    (a : Co V) (v : V) :
    p v*(pair s (clockShift s a f) (curl s a) v - pair s a (curl s a) v) =
    div s (mult p (mult f (curl s a))) v -
    (del s.x p v*(f (s.x v)*(curl s a).x (s.x v))+
     del s.y p v*(f (s.y v)*(curl s a).y (s.y v))+
     del s.z p v*(f (s.z v)*(curl s a).z (s.z v))) := by
  rw [kelvinCoboundary]
  simp only [div,mult,del]
  grind

/-- The exact discrete circular mean of sin(X)[cos(X)-cos(X+q)]
from the corresponding first two moments; no continuous integral
substituted for a finite grid. -/
theorem xQuadrature (mixed sin2 d t : Rat)
    (hm : mixed=0) (hs : sin2=1/2) :
    (1-d)*mixed+t*sin2=t/2 := by rw [hm,hs]; grind

theorem yQuadrature (mixed cos2 d t : Rat)
    (hm : mixed=0) (hc : cos2=1/2) :
    (d-1)*mixed+t*cos2=t/2 := by rw [hm,hc]; grind

theorem jointQuadrature (mu k l sig b q r : Rat) (h : mu≠0) :
    (sig*b*k/4)*q*r*mu^2*l=(sig*b/4)*(k*mu*q)*(l*mu*r) := by grind

end LQG.Canonical.CubicDustKelvinWard