import Std

/-! Algebra used by the actual joint scalar/vector face rows. The
codimension-three Sobolev-capacity argument and infinite Peter--Weyl
domain theorem are analytic, not smuggled in as hypotheses of a Lean
LQG proof. The identities below are symbolic (no spin cutoff). -/
namespace LQG.Canonical.CubicDustParityKernelDisintegration

structure Coeff where
  t : Rat
  i : Rat
  j : Rat
  k : Rat
  deriving DecidableEq

def normSq (p : Coeff) := p.t^2+p.i^2+p.j^2+p.k^2
def scale (a : Rat) (p : Coeff) : Coeff := ⟨a*p.t,a*p.i,a*p.j,a*p.k⟩
/-- Left multiplication by the pure quaternion x i + y j + z k. -/
def left (x y z : Rat) (p : Coeff) : Coeff :=
  ⟨-x*p.i-y*p.j-z*p.k, x*p.t+y*p.k-z*p.j,
   y*p.t+z*p.i-x*p.k, z*p.t+x*p.j-y*p.i⟩

theorem squarePure (x y z : Rat) (p : Coeff) :
    left x y z (left x y z p)=scale (-(x^2+y^2+z^2)) p := by
  unfold left scale; congr 1 <;> grind

theorem normPure (x y z : Rat) (p : Coeff) :
    normSq (left x y z p)=(x^2+y^2+z^2)*normSq p := by
  unfold normSq left; grind

/-- M=Q(p)+iQ(q), with Q the two-dimensional complex representation of
real quaternions. Hilbert--Schmidt square = 2 (||p||²+||q||²).
Summed squares of the four Pauli traces of (U-U⁻¹)M are exactly the
right multiple of the FULL matrix norm, also for complex M. -/
theorem allFourTraces (x y z : Rat) (p q : Coeff) :
    4*(normSq (left (2*x) (2*y) (2*z) p)+normSq (left (2*x) (2*y) (2*z) q)) =
    8*(x^2+y^2+z^2)*(2*(normSq p+normSq q)) := by
  rw [normPure, normPure]; grind

/-- Real and imaginary components of a complex matrix follow separately.
Multiplication by the conventional i in Pauli-Y changes no zero. -/
theorem pauliTraceComplete (a b c d : Rat) (h0 : a+d=0) (h3 : a-d=0)
    (h1 : b+c=0) (h2 : b-c=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by grind

/-- Dyadic boundary energy of the logarithmic codimension-two cutoff:
m annuli with gradient 1/(m r), each of volume at most Cr². -/
theorem criticalShellBudget (m r C g vol : Rat) (hm : 0<m) (hr : 0<r)
    (hgn : 0≤g) (hg : g*m*r=1) (hv : vol≤C*r^2) : m*g^2*vol*m ≤ C := by
  have h : g^2*vol≤g^2*(C*r^2) := Rat.mul_le_mul_of_nonneg_left hv (Rat.pow_nonneg hgn)
  have hs : (g*m*r)^2=1 := by rw [hg]; decide
  have h' : m^2*(g^2*vol)≤m^2*(g^2*(C*r^2)) :=
    Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_of_lt hm))
  grind

#print axioms squarePure
#print axioms normPure
#print axioms allFourTraces
#print axioms pauliTraceComplete
#print axioms criticalShellBudget
end LQG.Canonical.CubicDustParityKernelDisintegration
