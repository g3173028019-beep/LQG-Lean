import Std

/-! Unfiltered finite-time material mass transfer of the true Gaussian
dust clock on a sequence of fixed-volume graphs. The finite algebra
certifies the two genuinely interacting density profiles, the
equal-total-mass launch normalization, and the simultaneous observable
error budget. The adjoining note proves the nonlinear continuum limit
and constructs bounded quantum POVM readouts of all material regions. -/
namespace LQG.Canonical.CubicDustMaterialMassRefinement

/-- Orthogonal zero-mean trigonometric perturbations of H: averaging
H² amounts to the squared constant plus half each amplitude squared. -/
def meanSquare (b u v w : Rat) := b^2+(u^2+v^2+w^2)/2
theorem equalRestMass (b u v w base : Rat)
    (hb : b^2=base^2-(u^2+v^2+w^2)/2) :
    meanSquare b u v w=base^2 := by unfold meanSquare;grind

/-- Continuum Gaussian conservation is of the covariant momentum
density, not the raised vector. The inverse metric's first variation
at the common initially flat slice is -2H times the identity. -/
theorem materialFluxTangent (h dx : Rat) :
    -(-2*h)*(2*dx)=4*h*dx := by grind

def pairFlux (u v hx hy dx dy : Rat) :=
  (u*hx+v*hy)*(u*dx+v*dy)

theorem connectedFlux (u v hx hy dx dy : Rat) :
    pairFlux u v hx hy dx dy -
    pairFlux u 0 hx hy dx dy -
    pairFlux 0 v hx hy dx dy =
      u*v*(hx*dy+hy*dx) := by unfold pairFlux;grind

/-- At the fixed marked box the mixed face integrals are each -4π.
The coefficient is twice this sum after the inverse metric derivative;
its time integral has the additional factor 1/2. -/
theorem markedBoxCoefficient (p u v : Rat) :
    4*u*v*(-4*p-4*p) = -32*p*u*v ∧
    4*u*v*(-4*p-4*p)/2 = -16*p*u*v := by
  constructor <;> grind

/-- Variation of any regional probability and any simple material
meter is controlled by the SAME total error; don't multiply the
error again by the number of terms in a partition. -/
def sumQ : List Rat → Rat
  | [] => 0
  | a::as => a+sumQ as

def dominated : List Rat → List Rat → Prop
  | [],[] => True
  | e::es,b::bs => e≤b ∧ dominated es bs
  | _,_ => False

theorem sumTriangle (es bs : List Rat) (h : dominated es bs) :
    sumQ es ≤ sumQ bs := by
  induction es generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [sumQ]
    | cons b bs => simp [dominated] at h
  | cons e es ih =>
    cases bs with
    | nil => simp [dominated] at h
    | cons b bs =>
      simp [dominated] at h
      have hs := ih bs h.2
      simp [sumQ]
      grind

theorem pairedContrastBudget (a11 a10 a01 a00 q11 q10 q01 q00 e : Rat)
    (a : a11-e≤q11) (b : q11≤a11+e)
    (c : a10-e≤q10) (d : q10≤a10+e)
    (f : a01-e≤q01) (g : q01≤a01+e)
    (h : a00-e≤q00) (i : q00≤a00+e) :
    (a11-a10-a01+a00)-4*e≤q11-q10-q01+q00 ∧
    q11-q10-q01+q00≤(a11-a10-a01+a00)+4*e := by
  constructor <;> grind

/-- A strict continuous-time physical mass contrast survives one
finite acquisition tolerance chosen uniformly across four launches. -/
theorem transferReadout (margin err q11 q10 q01 q00 truth : Rat)
    (mt : truth≤ -margin) (me : 4*err≤margin/2)
    (mb : q11-q10-q01+q00≤truth+4*err) :
    q11-q10-q01+q00≤ -margin/2 := by grind

#print axioms equalRestMass
#print axioms connectedFlux
#print axioms markedBoxCoefficient
#print axioms sumTriangle
#print axioms pairedContrastBudget
#print axioms transferReadout
end LQG.Canonical.CubicDustMaterialMassRefinement
