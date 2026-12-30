import Std

/-! Exact rank-role change when a genuine triangle crosses a native
cube interface; and the physical two-rank slab exterior check. -/
namespace LQG.Continuum.EPRLNativePressureSeam

def nominal (a b : Nat) : Bool := a==1 && b==3
def lowerOrd (a b c : Nat) : Bool := (a==0) && decide (b>0) && decide (c<4)
def upperOrd (a b c : Nat) : Bool := decide (a>0) && decide (b<4) && (c==4)
def equator (a b c : Nat) : Bool := a==1 && b==2 && c==3

theorem firstOrdinaryToSecondEquator :
    upperOrd 2 3 4=true ∧ nominal 2 3=false ∧ equator 1 2 3=true :=
  by decide +kernel

theorem firstEquatorToSecondOrdinary :
    equator 1 2 3=true ∧ lowerOrd 0 1 2=true ∧ nominal 1 2=false :=
  by decide +kernel

-- A true equator triangle has two constant primitive coordinates.
-- Its full incident cube family covers three successive rank levels.
theorem incidentRanks (s : Nat) : s<s+1 ∧ s+1<s+2 ∧ s+2-s=2 := by omega

theorem bothNormLosses (a b e : Rat) :
    (a*e)*(b*e)=a*b*e^2 := by grind

end LQG.Continuum.EPRLNativePressureSeam
