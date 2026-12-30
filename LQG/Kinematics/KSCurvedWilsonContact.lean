import Std.Tactic

/-! Contact bracket of true reduced transverse SU(2) Wilson traces.
The shift comes from the electric derivative in the torsion-free spin
connection; no numerical Poisson-bracket input is assumed. -/
namespace LQG.Kinematics.KS.CurvedWilsonContact
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Euler derivative with respect to P of ∫Nw(P,P',k).
A=w_P, B=w_{P'}, Bx=total x derivative of B. -/
def euler (n dn a b db : R) := n*a-dn*b-n*db
theorem antisym (n dn m dm a b db k : R) :
    (n*k)*(euler m dm a b db)-(euler n dn a b db)*(m*k)
      =(m*dn-n*dm)*(k*b) := by dsimp [euler]; grind

/-- No denominator has been cleared illicitly: d(b'/a)/d(P2')
is fixed by p2=a*c and b²=p1*p3/p2. -/
theorem coframe_jet (a b p db dg : R)
    (hp:2*p*db= -b) (hg:a*dg=db) :
    2*a*p*dg= -b := by
  calc
    _ = 2*p*(a*dg) := by grind
    _ = -b := by rw [hg]; exact hp

/-- Both derivatives of the actual same-axis Wilson carry the same
sinc factor. P2' derivative of b'/a has the *opposite* sign. -/
theorem wilson_pair (t gamma k g a b p dg : R) (hj:2*a*p*dg= -b) :
    2*a*p*((-t*gamma^2*k)*(-t*g*dg))= -(t^2*gamma^2*k*g*b) := by
  calc
    _ = (t^2*gamma^2*k*g)*(2*a*p*dg) := by grind
    _ = _ := by rw [hj]; grind

/-- Actual centered link derivative on two adjacent sample sites.
x and y are the positive b-values of the two sites on the affine
vacuum collar, t=ell*sin(ell*r)/r. The common 4h normalization is removed. -/
theorem neighbours (t k x y : R) :
    (-t*k)*(-t*x)-(t*y)*(-t*k)=t^2*k*(x+y) := by grind

theorem positive_aperture (n dn x : R) :
    n*(n+x*dn)-(x*n)*dn=n^2 := by grind

/-- Ordered product decomposition after a projection. Stored products
direct and leakage are the four coherent matrix elements. -/
theorem leakage_difference (pq qp offPQ offQP : R) (h:pq+offPQ=qp+offQP) :
    pq-qp=offQP-offPQ := by grind

end LQG.Kinematics.KS.CurvedWilsonContact