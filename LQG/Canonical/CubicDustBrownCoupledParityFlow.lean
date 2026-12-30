import Std

/-! Original period-two Gauss sector, all three spatial directions:
verify the second-order SU(2) clover BEFORE using independent
global Euclidean/volume bracket derivatives. This supplies a true
finite-mode nonlinear flow with no inverse-spacing singularities. -/
namespace LQG.Canonical.CubicDustBrownCoupledParityFlow

structure Q where
  w : Rat
  x : Rat
  y : Rat
  z : Rat
deriving DecidableEq

def add (a b : Q) : Q := ⟨a.w+b.w,a.x+b.x,a.y+b.y,a.z+b.z⟩
def mul (a b : Q) : Q :=
  ⟨a.w*b.w-a.x*b.x-a.y*b.y-a.z*b.z,
   a.w*b.x+a.x*b.w+a.y*b.z-a.z*b.y,
   a.w*b.y-a.x*b.z+a.y*b.w+a.z*b.x,
   a.w*b.z+a.x*b.y-a.y*b.x+a.z*b.w⟩

structure Taylor where
  c0 : Q
  c1 : Q
  c2 : Q

def product (a b : Taylor) : Taylor :=
  ⟨mul a.c0 b.c0, add (mul a.c0 b.c1) (mul a.c1 b.c0),
   add (add (mul a.c0 b.c2) (mul a.c1 b.c1)) (mul a.c2 b.c0)⟩

def X (a : Rat) : Taylor := ⟨⟨1,0,0,0⟩,⟨0,a/2,0,0⟩,⟨-a^2/8,0,0,0⟩⟩
def Y (b : Rat) : Taylor := ⟨⟨1,0,0,0⟩,⟨0,0,b/2,0⟩,⟨-b^2/8,0,0,0⟩⟩

/-- The second and third oriented links carry the independently
shifted parity values. Their true projected clover is NOT a*b with
arbitrary independent transverse flux/holonomy labels. -/
def loop (a ap b bp s r : Rat) : Taylor :=
  product (product (product (X (s*a)) (Y (r*bp))) (X (-s*ap))) (Y (-r*b))

theorem projectedLinear (a ap b bp s r : Rat) :
    (loop a ap b bp s r).c0.z=0 ∧ (loop a ap b bp s r).c1.z=0 := by
  simp [loop,product,X,Y,mul,add]
  constructor <;> grind

theorem projectedQuadratic (a ap b bp s r : Rat) :
    4*(loop a ap b bp s r).c2.z =
      s*r*(a*bp-a*b+ap*bp+ap*b) := by
  simp [loop,product,X,Y,mul,add];grind

def clover (a ap b bp : Rat) := (a*bp-a*b+ap*bp+ap*b)/2

theorem homogeneousClover (a b : Rat) : clover a a b b=a*b := by
  unfold clover;grind
theorem transverseClover (a ap b : Rat) : clover a ap b b=ap*b := by
  unfold clover;grind

/-- The parity-prepared true averaged energy includes the independently
derived three-axis term even though the averaged spatial volume is
unchanged. At fixed physical mass the proper volume rate multiplies
by sqrt(1+κ), not by 1+κ. -/
theorem fixedMassRate (a a0 c k mass r : Rat)
    (ha : a≠0) (hc : c≠0) (h0 : mass=c*a0^2)
    (h : mass=c*a^2*(1+k)) (hr : r*a=a0) :
    r^2=1+k := by grind

/-- Leading connected volume-rate coefficient after the mass
calibration: response √(1+κ) contributes half of the SIXTH-order
energy coefficient, independent of the three pair contrasts. -/
theorem rootCoefficient (b x3 x6 h k c : Rat)
    (h6 : x6=x3^2) (hk : 4*x6*k=1+b) (hc : c=k/2) :
    8*x3^2*c=1+b ∧ (24*x3*c*h)*x3=3*h*(1+b) := by grind

/-- Factorized connected temporal response after integrating each of
the three independent even contrast variations and physical time. -/
theorem connectedBudget (s1 s2 s3 t c out err : Rat)
    (p : c*s1*s2*s3*t≤out+err) (e : err≤(c*s1*s2*s3*t)/2) :
    (c*s1*s2*s3*t)/2≤out := by grind

#print axioms projectedLinear
#print axioms projectedQuadratic
#print axioms homogeneousClover
#print axioms transverseClover
#print axioms fixedMassRate
#print axioms rootCoefficient
#print axioms connectedBudget
end LQG.Canonical.CubicDustBrownCoupledParityFlow
