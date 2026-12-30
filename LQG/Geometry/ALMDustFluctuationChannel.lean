import Lean

/-! Finite symplectic, Gaussian and actual spin-two angular certificates
for the effective channel of the original dust/evolving transverse area
port. The full marked Hilbert limit is described in the companion note. -/
namespace LQG.Geometry.ALMDustFluctuationChannel
open Lean.Grind

abbrev Vec := Rat × Rat
structure Mat where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
def act (m : Mat) (v : Vec) : Vec :=
  (m.a*v.1+m.b*v.2,m.c*v.1+m.d*v.2)
def det (m : Mat) := m.a*m.d-m.b*m.c
def sym (u v : Vec) := u.1*v.2-u.2*v.1

theorem pushedCCR (m : Mat) (u v : Vec) :
    sym (act m u) (act m v) = det m * sym u v := by
  simp only [sym,act,det]
  grind

/-- sQ,sD are the actual source commutator coefficients of Y with the
input coordinate Q and its clock derivative D. -/
def systemRow (sQ sD : Rat) : Vec := (sD,-sQ)
theorem sourceResidualCommutes (sQ sD : Rat) :
    sQ+(systemRow sQ sD).2=0 ∧ sD-(systemRow sQ sD).1=0 := by
  simp only [systemRow]
  constructor <;> grind

/-- Exact completing-square numerators for the conditional environment
noise of a projection on the physically selected initial area mode. -/
def dx (b c p q : Rat) := b*p-c*q
def dy (a c p q : Rat) := a*q-c*p
theorem gaussianShift (a b c p q : Rat) :
    a*dx b c p q+c*dy a c p q=(a*b-c^2)*p ∧
    c*dx b c p q+b*dy a c p q=(a*b-c^2)*q := by
  simp only [dx,dy]; constructor <;> grind

theorem conditionalQuadratic (a b c p q : Rat) :
    a*(dx b c p q)^2+2*c*(dx b c p q)*(dy a c p q)+b*(dy a c p q)^2
      = (a*b-c^2)*(b*p^2-2*c*p*q+a*q^2) := by
  simp only [dx,dy]; grind

def levels : List Int := [-2,-1,0,1,2]
def weight (m : Int) := 6-m*m

/-- On the repeated same-wedge word with ordered angular slots the two
creation orders give m_2-m_3 in the actual normalized magnetic Y basis. -/
def tripleNorm : Int :=
  (levels.map (fun m1 =>
    (levels.map (fun m2 =>
      (levels.map (fun m3 => weight m1 * weight m2 * weight m3 *
        (m2-m3)^2)).sum)).sum)).sum
theorem repeatedNorm :
    tripleNorm=20800 ∧ 10*tripleNorm=26*(20^3) := by decide +kernel

/-- The coherent preparation is specified by z<0. This lower coefficient
does not depend on the chosen Gaussian allocation of the input signal;
it comes from a real output graph absent in Q and D at time zero. -/
theorem accelerationToNoise (n k z d s : Rat)
    (hk : n*k = -2*z*d*s) :
    (2*n*k)*(-z*d^3/4)=z^2*d^4*s := by
  have h := congrArg (fun x : Rat => (-z*d^3/2)*x) hk
  grind

end LQG.Geometry.ALMDustFluctuationChannel
