import Init.Grind
namespace LQG.Continuum.EPRLReggeSupercriticalFullFrame

/-- Spinor creation polynomials at two tilted poles about the same transverse line. -/
theorem tiltProduct (c d u v : Rat) (hu : c^2+d^2=1) :
    (c*u+d*v)*(d*u+c*v)=u*v+c*d*(u^2+v^2) := by grind

theorem singletContraction (c d : Rat) (hu : c^2+d^2=1) :
    (c^2-d^2)^2=1-(2*c*d)^2 := by grind

/-- Exact central Laurent coefficient at low light coupling spin. -/
theorem secondMoment (t : Rat) : 1+2*(t/2)^2=1+t^2/2 := by grind

end LQG.Continuum.EPRLReggeSupercriticalFullFrame
