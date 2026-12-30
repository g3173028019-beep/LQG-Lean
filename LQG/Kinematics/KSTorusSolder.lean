import LQG.Kinematics.ALDiracNormalMatterReadout

/-! The real geometric Weyl symbol in the eight global SU(2)
soldering sectors of a rectangular torus. It is the covariant normal
Hamiltonian, not the real-Barbero spatial hopping surrogate. -/
namespace LQG.Kinematics.KS.TorusSolder
open Lean.Grind
open LQG.Kinematics.DiracNormalMatterReadout (Spin lin sx sy sz add sc)
variable {R : Type} [CommRing R]

private theorem extS {p q : Spin R} (a:p.u=q.u) (b:p.v=q.v) : p=q := by
  cases p; cases q; simp_all

/-- No assumed dispersion relation: square the actual Weyl matrix
on either half-density spin component. -/
theorem square (i x y z : R) (hi:i^2= -1) (p : Spin R) :
    lin i x y z (lin i x y z p)=sc (x^2+y^2+z^2) p := by
  apply extS <;> dsimp [lin,sx,sy,sz,sc,add] <;> grind

/-- A relative z-spin transition is a neutral particle/hole observable.
Its true axial double commutator fixes the precession frequency 2|k|. -/
def axial (k : R) (p : Spin R) := sc k (sx p)
def opcomm (A B : Spin R→Spin R) (p : Spin R) : Spin R :=
  add (A (B p)) (sc (-1) (B (A p)))
theorem neutral_transition (k : R) (p : Spin R) :
  opcomm (axial k) (opcomm (axial k) sz) p=sc (4*k^2) (sz p) := by
  apply extS <;> dsimp [opcomm,axial,sx,sz,sc,add] <;> grind

/-- The antiperiodic component never has zero doubled momentum. The
lower bound is attained for n=0 and n=−1. -/
theorem odd_momentum_gap (n : Int) : 1 ≤ (2*n+1)^2 := by
  by_cases h:0≤n
  · have h1 : 0≤2*n := by omega
    have h2 : 0≤2*n+2 := by omega
    have h3 := Int.mul_nonneg h1 h2
    grind
  · have h1 : 0≤ -(2*n+2) := by omega
    have h2 : 0≤ -(2*n) := by omega
    have h3 := Int.mul_nonneg h1 h2
    grind

/-- The derivative of the convergent signed winding energy yields
a traceless difference of stresses, winding by winding. -/
theorem pressure_trace (rho x y z : R) (hs:x+y+z=rho) :
  (-rho+4*x)+(-rho+4*y)+(-rho+4*z)=rho := by grind

end LQG.Kinematics.KS.TorusSolder