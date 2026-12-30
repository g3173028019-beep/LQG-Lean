import LQG.Kinematics.WilsonPetalOrientation

/-! Actual SU(2) power recurrence for a regulated Kasner circle holonomy. -/
namespace LQG.Kinematics.KS.CurvedKasner
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
variable {R : Type} [CommRing R]

def powQ (q : Q R) : Nat → Q R
  | 0 => Q.eye
  | n+1 => (powQ q n).prod q

def cheb (z : R) : Nat → R
  | 0 => 1
  | 1 => z
  | n+2 => 2*z*cheb z (n+1)-cheb z n

theorem two_steps (p q : Q R) (hq : q.norm=1) :
    ((p.prod q).prod q).s=2*q.s*(p.prod q).s-p.s := by
  dsimp [Q.prod,Q.norm,V.dot,V.plus,V.scale,V.cross] at *
  grind

theorem all_powers (q : Q R) (hq : q.norm=1) :
    ∀ n, (powQ q n).s=cheb q.s n
  | 0 => rfl
  | 1 => by dsimp [powQ,Q.eye,Q.prod,V.zero,V.dot,cheb]; grind
  | n+2 => by
    calc
      (powQ q (n+2)).s = 2*q.s*(powQ q (n+1)).s-(powQ q n).s :=
        two_steps (powQ q n) q hq
      _ = cheb q.s (n+2) := by
        change 2*q.s*(powQ q (n+1)).s-(powQ q n).s =
          2*q.s*cheb q.s (n+1)-cheb q.s n
        rw [all_powers q hq (n+1),all_powers q hq n]

/-- The constant generator of the rotating circle frame contains an
orthogonal spin-connection-of-the-frame component of length one. -/
theorem rotating_norm (q : R) :
   (⟨0,⟨q,0,-1⟩⟩ : Q R).norm=q^2+1 := by
  dsimp [Q.norm,V.dot]
  grind

/-- Scalar part of the one-step product of the rotating transverse
axis and the ordered fixed x-axis segment, using actual quaternion
multiplication rather than an assumed trace. -/
theorem one_polygon_step (a b c d : R) :
   ((⟨a,⟨0,0,-b⟩⟩ : Q R).prod (⟨c,⟨d,0,0⟩⟩ : Q R)).s=a*c := by
  dsimp [Q.prod,V.dot]
  grind

end LQG.Kinematics.KS.CurvedKasner
