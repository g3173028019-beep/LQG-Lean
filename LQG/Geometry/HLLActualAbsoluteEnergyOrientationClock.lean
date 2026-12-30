import Lean

/-! Signed vs absolute physical energy: the orientation flip relates +E
and -E, not vectors confined to one signed-energy eigenvalue. -/
namespace LQG.Geometry.HLLActualAbsoluteEnergyOrientationClock

structure Doublet where
  pos : Int
  neg : Int
  deriving DecidableEq

def inv (x : Doublet) : Doublet := ⟨x.neg,x.pos⟩
def signed (e : Int) (x : Doublet) : Doublet := ⟨e*x.pos,-e*x.neg⟩
def absolute (e : Int) (x : Doublet) : Doublet := ⟨e*x.pos,e*x.neg⟩
def minus (x : Doublet) : Doublet := ⟨-x.pos,-x.neg⟩

theorem flipInvolution (x : Doublet) : inv (inv x)=x := rfl

theorem signedOdd (e : Int) (x : Doublet) :
    inv (signed e (inv x))=minus (signed e x) := by
  cases x with
  | mk p n => simp [inv,signed,minus] <;> grind

theorem absoluteEven (e : Int) (x : Doublet) :
    inv (absolute e (inv x))=absolute e x := rfl

/-- On pair-symmetric initial amplitudes the opposite signed contributions
have exactly opposite first moments irrespective of the size of E. -/
theorem evenExpectation (e a : Int) : e*a^2+(-e)*a^2=0 := by grind

inductive Winding where | x | y | z deriving DecidableEq
def flipAtFixedWinding (u : Winding × Doublet) := (u.1,inv u.2)

theorem stillSameCut (u : Winding × Doublet) :
    (flipAtFixedWinding u).1=u.1 := rfl

/-- In units g/4, both unwanted tails are no larger than one unit.
The middle must contribute at least half the four-unit transition. -/
theorem mixedBandLower (g lo hi mid : Int)
    (h : 4*g≤lo+hi+mid) (hl : lo≤g) (hh : hi≤g) : 2*g≤mid := by omega

/-- Cross-multiplied quarter lower bound for a time-averaged oscillation. -/
theorem lateQuarter (w h : Int) (hwin : 2*h≤w) : w≤2*w-2*h := by omega

end LQG.Geometry.HLLActualAbsoluteEnergyOrientationClock
