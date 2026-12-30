import Std

namespace LQG.Canonical.CubicDustPositiveLambdaCycle

/-- B=β², A=1+B. On the limiting clock profile put
s=sinh(√λ(t_end-t)), z=1/y, and √λ x=s/z. -/
def zed (B s : Rat) : Rat := 1+B+B*s^2

theorem limitEnergy (B s : Rat) :
    zed B s-(1+B)=B*s^2 := by unfold zed; grind

/-- The actual positive-root equation selects the sign of xdot; this
is its squared dynamical check with the hyperbolic derivative. -/
theorem limitVelocity (B s c : Rat) (hc : c^2=1+s^2) :
    (zed B s-1)*(zed B s-2*(1+B))^2 =
      B*(c*((1+B)-B*s^2))^2 := by
  have h1 : zed B s-1=B*c^2 := by rw [hc]; unfold zed; grind
  have h2 : zed B s-2*(1+B) = -((1+B)-B*s^2) := by unfold zed; grind
  rw [h1,h2]
  grind

/-- The mass cap has exactly quadratic contact at the static
radius: C=3λr² and the mass maximum is 2λr³. -/
theorem staticContact (lam a r : Rat) :
    2*lam*r^3-(3*lam*r^2*a-lam*a^3)=lam*(a-r)^2*(a+2*r) := by grind

/-- The three radial roots are L,U,−L−U. This exact factorization
removes both turn singularities in the physical-time quadrature. -/
theorem turnFactor (x l u : Rat) :
    (x-l)*(u-x)*(x+l+u) =
      -x^3+(l^2+l*u+u^2)*x-l*u*(l+u) := by grind

structure Quat where
  w : Rat
  i : Rat
  j : Rat
  k : Rat

def prodQ (p q : Quat) : Quat :=
  ⟨p.w*q.w-p.i*q.i-p.j*q.j-p.k*q.k,
   p.w*q.i+p.i*q.w+p.j*q.k-p.k*q.j,
   p.w*q.j-p.i*q.k+p.j*q.w+p.k*q.i,
   p.w*q.k+p.i*q.j-p.j*q.i+p.k*q.w⟩

def edgeX (c s : Rat) : Quat := ⟨c,s,0,0⟩
def edgeY (c s : Rat) : Quat := ⟨c,0,s,0⟩

/-- The actual SU(2) fundamental normalized plaquette trace is the
scalar quaternion component of the group commutator. This is a
gauge-invariant closed loop, not the trace of an open edge. -/
theorem plaquetteTrace (c s : Rat) :
    (prodQ (prodQ (prodQ (edgeX c s) (edgeY c s))
      (edgeX c (-s))) (edgeY c (-s))).w =
    (c^2+s^2)^2-2*s^4 := by simp only [prodQ, edgeX, edgeY]; grind

/-- β=3/4 gives cos b=3/5 at the returning small-cell endpoint,
so its normalized Wilson trace is strictly different from 1. -/
theorem returnPlaquette :
    (1:Rat)-(1-(3:Rat)/5)^2/2=23/25 := by decide +kernel

end LQG.Canonical.CubicDustPositiveLambdaCycle
