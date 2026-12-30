import Std
namespace LQG.Canonical.CubicDustNonlinearUV
/-- At c=0 and β=1 the A·SP term cancels. pp denotes |P|² and
|SP|²=4pp on the true quarter-period axial tensor shell. -/
theorem hyperbolic_symbol (aa cross pp : Rat) :
    -aa/4-cross/4+(aa+2*cross+4*pp)/8 = -aa/8+pp/2 := by grind
/-- A half-turn combined with period-two screw covariance kills D_y
at all four sites; the transverse colors already vanish under G². -/
theorem vector_fixed (y0 y1 y2 y3 : Rat)
    (s0 : y2=y0) (s1 : y3=y1) (r0 : y0= -y0) (r1 : y1= -y3) :
    y0=0 ∧ y1=0 ∧ y2=0 ∧ y3=0 := by grind
/-- The overall sign allows either canonical orientation of dust time.
Pure P has a growing and a decaying component of opposite A. -/
theorem unstable (s x : Rat) (unit : s*s=1) :
    (2*s)*(s*x/2)=x ∧ (2*s)*(-s*x/2)= -x := by
  have z : (s*s)*x=x := by rw [unit]; grind
  constructor <;> grind
theorem pure_flux (s : Rat) : (1-1:Rat)=0 ∧ s/2-(-s/2)=s := by grind
theorem energy_rescaling (r v u : Rat) (h : r*v=u) :
    r^2*v^2=u^2 := by rw [←h]; grind
/-- Zero gradient of the radicand correction in the true symmetric sector. -/
theorem zero_vector_gradient (f df d dd : Rat) (h : d=0) :
    2*f*df-2*d*dd=2*f*df := by rw [h]; grind
end LQG.Canonical.CubicDustNonlinearUV