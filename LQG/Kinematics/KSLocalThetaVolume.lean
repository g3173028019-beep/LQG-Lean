import Std.Tactic

/-! A true four-path extension of the local de Sitter theta graph:
nonzero oriented AL cubics at both vertices, with exact Gauss closure. -/
namespace LQG.Kinematics.KS.LocalThetaVolume
open Lean.Grind

structure V (R : Type) where
  x : R
  y : R
  z : R
deriving DecidableEq

def add {R : Type} [CommRing R] (a b : V R) : V R :=
  ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def neg {R : Type} [CommRing R] (a : V R) : V R := ⟨-a.x,-a.y,-a.z⟩
def dot {R : Type} [CommRing R] (a b : V R) :=
  a.x*b.x+a.y*b.y+a.z*b.z
def cross {R : Type} [CommRing R] (a b : V R) : V R :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def det {R : Type} [CommRing R] (a b c : V R) := dot a (cross b c)

def stem : V Int := ⟨8,-1,0⟩
def short : V Int := ⟨0,0,2⟩
def long : V Int := ⟨-8,0,0⟩
def extra : V Int := ⟨0,1,-2⟩

theorem extra_loop_area :
    add (cross (⟨-1,-1,-1⟩:V Int) ⟨0,2,1⟩)
        (cross ⟨0,2,1⟩ ⟨0,1,0⟩)=extra := by decide +kernel

theorem physical_closure :
    add (add stem short) (add long extra)=(⟨0,0,0⟩:V Int) := by
  decide +kernel

def sig (n : Int) : Int := if n>0 then 1 else if n<0 then -1 else 0
def q (a b c d x y z w : V Int) : Int :=
  sig (det a b c)*det x y z+sig (det a b d)*det x y w+
    sig (det a c d)*det x z w+sig (det b c d)*det y z w

/-- Actual outgoing tangent patterns at the two graph vertices.
Fluxes are doubled to avoid a half-integer in the extra-loop area. -/
theorem oriented_al_volumes :
    q ⟨0,1,0⟩ ⟨1,0,0⟩ ⟨0,0,1⟩ ⟨-1,-1,-1⟩
      stem short long extra = -64 ∧
    q ⟨0,-1,0⟩ ⟨1,-1,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩
      (neg stem) (neg short) (neg long) (neg extra) = 32 := by
  decide +kernel

/-- If the flux is on the actual loop's quaternion axis, the
vector part of the commutator vanishes for every holonomy angle. -/
theorem axis_commutes {R : Type} [CommRing R] (v : V R) (c : R) :
    cross v ⟨c*v.x,c*v.y,c*v.z⟩=⟨0,0,0⟩ ∧
    cross ⟨c*v.x,c*v.y,c*v.z⟩ v=⟨0,0,0⟩ := by
  cases v
  constructor <;> simp only [cross] <;> congr 1 <;> grind only

end LQG.Kinematics.KS.LocalThetaVolume
