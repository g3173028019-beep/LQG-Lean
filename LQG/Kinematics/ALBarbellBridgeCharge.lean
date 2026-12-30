import LQG.Kinematics.WilsonGraphFrame
/-! A link joining two genuine gauge-invariant SU(2) circle orbits.
Its charge multipoles are magnetic-zero matrix elements.  Verify the
actual spin-two tensor contraction and the all-degree nodal pattern
at perpendicular holonomy axes. -/
namespace LQG.Kinematics.BarbellBridgeCharge
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]

def nval : Nat → R
 | 0=>0
 | n+1=>nval n+1

/-- j! times the jth zonal Legendre polynomial. This removes divisions,
so the same recurrence and parity identities hold over any base ring. -/
def zonal (x:R) : Nat → R
  | 0 => 1
  | 1 => x
  | n+2 => (2*(nval n:R)+3)*x*zonal x (n+1) -
                  ((nval n:R)+1)^2*zonal x n
theorem next (x:R)(n:Nat) : zonal x (n+2)=(2*(nval n:R)+3)*x*zonal x (n+1)-
               ((nval n:R)+1)^2*zonal x n := rfl
def evenOrigin : Nat → R
 | 0=>1
 | n+1=> -((nval (2*n):R)+1)^2*evenOrigin n

theorem origin (n:Nat) : zonal (0:R) (2*n)=evenOrigin n ∧
                             zonal (0:R) (2*n+1)=0 := by
 induction n with
 | zero=>exact ⟨rfl,rfl⟩
 | succ n ih=>
   constructor
   · rw [show 2*(n+1)=2*n+2 by omega,next,ih.1]
     dsimp [evenOrigin];grind
   · rw [show 2*(n+1)+1=(2*n+1)+2 by omega,next,ih.2]
     grind

theorem antipodal (x:R)(n:Nat) :
   zonal (-x) (2*n) = zonal x (2*n) ∧
   zonal (-x) (2*n+1) = -zonal x (2*n+1) := by
 induction n with
 | zero=>exact ⟨rfl,rfl⟩
 | succ n ih=>
   have e : zonal (-x) (2*n+2)=zonal x (2*n+2) := by
     rw [next (-x) (2*n),next x (2*n),ih.1,ih.2];grind
   constructor
   · simpa [show 2*(n+1)=2*n+2 by omega] using e
   · rw [show 2*(n+1)+1=(2*n+1)+2 by omega,next (-x) (2*n+1),next x (2*n+1),ih.2]
     rw [show 2*n+1+1=2*n+2 by omega,e];grind

structure Sym3 (R:Type) where
 xx:R
 yy:R
 zz:R
 xy:R
 xz:R
 yz:R
/-- Unnormalized traceless rank-two polarization for a UNIT axis,
written without an arbitrary frame choice. -/
def quadrupole (u:V R):Sym3 R:=
 ⟨3*u.x*u.x-1, 3*u.y*u.y-1, 3*u.z*u.z-1,
  3*u.x*u.y,3*u.x*u.z,3*u.y*u.z⟩
def contract (a b:Sym3 R):R := a.xx*b.xx+a.yy*b.yy+a.zz*b.zz+
                    2*(a.xy*b.xy+a.xz*b.xz+a.yz*b.yz)
theorem quadrupole_contract (u v:V R) :
 contract (quadrupole u) (quadrupole v) =
 9*(u.dot v)^2-3*(u.dot u+v.dot v)+3 :=by
 dsimp [quadrupole,contract,V.dot];grind
theorem true_spin_two (u v:V R)(hu:u.dot u=1)(hv:v.dot v=1) :
 contract (quadrupole u) (quadrupole v)=3*zonal (u.dot v) 2:=by
 rw [quadrupole_contract,hu,hv];dsimp [zonal,nval];grind
theorem spin_two_dark (u v:V R)(hu:u.dot u=1)(hv:v.dot v=1)
  (root:3*(u.dot v)^2=1) : contract (quadrupole u) (quadrupole v)=0:=by
 rw [quadrupole_contract,hu,hv];grind
#print axioms origin
#print axioms antipodal
#print axioms true_spin_two
#print axioms spin_two_dark
end LQG.Kinematics.BarbellBridgeCharge
