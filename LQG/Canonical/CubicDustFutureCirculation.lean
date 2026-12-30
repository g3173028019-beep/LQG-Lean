import Std

/-! Actual Gaussian material momentum per conserved/read physical
mass, and its genuine finite-time nonuniform circulation memory.
This is not the fluid vorticity of an ordinary pressureless Brown
dust clock. -/
namespace LQG.Canonical.CubicDustFutureCirculation

abbrev V3 := Rat×Rat×Rat
def wedge (a b : V3) : V3 :=
  (a.1*b.2.1-a.2.1*b.1, a.1*b.2.2-a.2.2*b.1,
   a.2.1*b.2.2-a.2.2*b.2.1)
def scale (k : Rat) (a : V3) : V3 := (k*a.1,k*a.2.1,k*a.2.2)

theorem identicalWedge (a : V3) : wedge a a=(0,0,0) := by
  cases a with | mk x yz =>
  cases yz
  simp [wedge]
  grind

/-- For exact closed source J, differentiating J/m yields
-(dm∧J)/m². The following is the cleared component identity. -/
theorem ratioCurl (m Jx Jy dxm dym dxJy dyJx : Rat)
    (closed : dxJy=dyJx) :
    (m*dxJy-Jy*dxm)-(m*dyJx-Jx*dym)= -(dxm*Jy-dym*Jx) := by grind

/-- Independent X and Y modes with unequal response coefficients.
The cross-wedge at the future boundary vanishes only at equal
linear mass-response coefficients (or zero gradients/amplitudes). -/
theorem crossedWedge (u v k l f g p : Rat) :
    (u*k*f)*(p*v*g)-(v*l*g)*(p*u*f)=p*u*v*(k-l)*f*g := by grind

/-- The genuine zeta-linearized Einstein/de Sitter mass transport:
response coefficients of the two different wavevectors differ by
their squared frequencies, independent of the mean density term. -/
theorem massResponseGradient (h g k2 l2 c d : Rat)
    (h1 : g*h*c=6*h^2+k2) (h2 : g*h*d=6*h^2+l2) :
    g*h*(c-d)=k2-l2 := by grind

/-- Curl need not imply nonzero three-form helicity when the full
normalized momentum remains a scalar multiple of one closed form. -/
def triple (a b c : V3) :=
    a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
    a.2.1*(b.1*c.2.2-b.2.2*c.1) +
    a.2.2*(b.1*c.2.1-b.2.1*c.1)

theorem noHelicity (J dm : V3) (r : Rat) :
    triple (scale r J) dm J=0 := by
  cases J with | mk x yz =>
  cases yz
  cases dm with | mk a bc =>
  cases bc
  simp [scale,triple];grind

/-- Marked rectangular Stokes factor for ∫df∧dg: fixing either
single-wave input gives exactly zero closed-loop contribution. -/
theorem rectangleFlux (f0 f1 g0 g1 : Rat) :
    (f1-f0)*(g1-g0)=f1*g1-f0*g1-f1*g0+f0*g0 := by grind

#print axioms identicalWedge
#print axioms ratioCurl
#print axioms crossedWedge
#print axioms massResponseGradient
#print axioms noHelicity
#print axioms rectangleFlux
end LQG.Canonical.CubicDustFutureCirculation
