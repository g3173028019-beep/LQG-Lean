import Init.Grind
namespace LQG.Continuum.EPRLReggeMesoscopicSpinLog

/-- Common/difference boost variables keep the large hinge term only on the latter. -/
theorem groundedBoost (a b h u v : Rat) :
    a*u^2+b*(u+v)^2+h*v^2=(a+b)*u^2+2*b*u*v+(b+h)*v^2 := by grind

theorem groundedDet (a b h : Rat) :
    (a+b)*(b+h)-b^2=a*b+(a+b)*h := by grind

/-- Primitive of (1-2a)^4: a purely polynomial finite-difference identity. -/
theorem integratedProfile (p q : Rat) :
  ((1-2*p)^5-(1-2*q)^5)/10 =
    (q-p)-4*(q^2-p^2)+8*(q^3-p^3)-8*(q^4-p^4)+(16/5)*(q^5-p^5) := by grind

theorem exampleBand :
    ((1-2*(1/20:Rat))^5-(1-2*(1/5:Rat))^5)/10=51273/1000000 := by decide +kernel

end LQG.Continuum.EPRLReggeMesoscopicSpinLog
