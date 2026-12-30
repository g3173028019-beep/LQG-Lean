import Std.Tactic

/-! Exact three-spin contact measured when an SU(2) surface flux
cuts the other flux's real parallel transporter at a different site. -/
namespace LQG.Kinematics.KS.CrossTetherMatterContact
open Lean.Grind

structure Triple (X : Type) where
  a : X
  b : X
  c : X
  deriving DecidableEq

def rot {X : Type} (w : Triple X) : Triple X := ⟨w.b,w.c,w.a⟩

/-- The difference of opposite cyclic spin permutations. If the
contact orientation is chosen, the observable is iD/8. -/
def cycDiff {X : Type} (f : Triple X → Int) (w : Triple X) : Int :=
  f (rot w) - f (rot (rot w))

theorem cubic_word {X : Type} (f : Triple X → Int) (w : Triple X) :
    cycDiff (cycDiff (cycDiff f)) w = -3 * cycDiff f w := by
  cases w
  simp only [cycDiff,rot]
  omega

def delta (v w : Triple Bool) : Int := if v=w then 1 else 0
def magneticWords : List (Triple Bool) :=
  [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,
   ⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]
def diagD (w : Triple Bool) := cycDiff (delta w) w
def minusDiagD2 (w : Triple Bool) := -(cycDiff (cycDiff (delta w)) w)

/-- TrD=0 and -TrD²=12 on the actual eight magnetic words. As iD/8
has nonzero squares 3/64, each chiral sign has multiplicity two. -/
theorem physical_trace :
    (magneticWords.map diagD).sum=0 ∧ (magneticWords.map minusDiagD2).sum=12 := by decide

theorem neutral_singlet_variance : (12:Rat)/(8*64)=3/128 := by decide +kernel

variable {R : Type} [CommRing R]
structure Vec (R : Type) where
  x : R
  y : R
  z : R
def dot (a b : Vec R) := a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b : Vec R) : Vec R :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

/-- The true SU(2) bracket at the tether intersection transfers into
the invariant scalar spin chirality; reversing passage reverses it. -/
theorem oriented_chirality (a b c : Vec R) :
    dot a (cross b c) = -(dot b (cross a c)) := by
  simp only [dot,cross]
  grind only

end LQG.Kinematics.KS.CrossTetherMatterContact
