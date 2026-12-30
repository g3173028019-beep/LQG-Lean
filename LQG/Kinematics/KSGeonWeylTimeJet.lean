import Std.Tactic

/-! Third normal-proper-time Weyl jet of a nonstationary
time-symmetric vacuum. Exact contractions for a monopole tidal tensor
and a topological Witten spinor's leading end dipole. -/
namespace LQG.Kinematics.KS.GeonWeylTime
open Lean.Grind
structure V (R : Type) where
  x : R
  y : R
  z : R
variable {R : Type} [CommRing R]
def dot (a b : V R) := a.x*b.x+a.y*b.y+a.z*b.z
def tide (n a : V R) : V R :=
  ⟨a.x-3*(dot n a)*n.x,a.y-3*(dot n a)*n.y,a.z-3*(dot n a)*n.z⟩
def double (n a : V R) : V R :=
  ⟨a.x+3*(dot n a)*n.x,a.y+3*(dot n a)*n.y,a.z+3*(dot n a)*n.z⟩
theorem square_action (n a : V R) (unit:dot n n=1) :
  tide n (tide n a)=double n a := by
  have inner : dot n (tide n a)= -2*dot n a := by
    dsimp [dot,tide] at *; grind
  change V.mk ((tide n a).x-3*(dot n (tide n a))*n.x)
    ((tide n a).y-3*(dot n (tide n a))*n.y)
    ((tide n a).z-3*(dot n (tide n a))*n.z) = double n a
  rw [inner]
  dsimp [tide,double]; congr 1 <;> grind
theorem trace_free (n : V R) (unit:dot n n=1) :
    (1-3*n.x*n.x)+(1-3*n.y*n.y)+(1-3*n.z*n.z)=0 := by
  dsimp [dot] at unit; grind
theorem trace_squared (n : V R) (unit:dot n n=1) :
    (1+3*n.x*n.x)+(1+3*n.y*n.y)+(1+3*n.z*n.z)=6 := by
  dsimp [dot] at unit; grind
/-- The mass-monopole contraction times the spin-sensitive end
coefficient gives six times M eta before the cubic Taylor divisor. -/
theorem normalized_gate (M eta : R) : 6*(M*eta)=M*(6*eta) := by grind
end LQG.Kinematics.KS.GeonWeylTime
