import Std

namespace LQG.Canonical.CubicDustTensorAiryClock

def c3 (r : Rat) : Rat := (3*r+5)/12
def c5 (r : Rat) : Rat := (19-15*r^2)/480
def c7abs (r : Rat) : Rat := (315*r^3+525*r^2+357*r+155)/40320

/-- Coefficients of (omega/k)^2 from the original sin² times
cosine expression. Squaring the signed right-moving frequency
fixes all three orders and the exceptional vanishing of c5. -/
theorem squaredDispersionJet (r : Rat) :
    -2*c3 r = -(3*r+5)/6 ∧
    (c3 r)^2+2*c5 r = (75*r+91)/360 ∧
    -2*c7abs r-2*c3 r*c5 r = -(189*r+205)/5040 := by
  unfold c3 c5 c7abs
  constructor
  · grind
  · constructor <;> grind

structure GaussianInt where
  re : Int
  im : Int
deriving DecidableEq

def root4 (m : Nat) : GaussianInt :=
  match m%4 with
  | 0 => ⟨1,0⟩
  | 1 => ⟨0,1⟩
  | 2 => ⟨-1,0⟩
  | _ => ⟨0,-1⟩

def copies (m : Nat) : GaussianInt :=
  let a := root4 m
  let b := root4 (2*m)
  let c := root4 (3*m)
  ⟨1+a.re+b.re-c.re, a.im+b.im-c.im⟩

def doubled (a : GaussianInt) : GaussianInt := ⟨2*a.re,2*a.im⟩

/-- Four translated right-moving pulse profiles carry coefficients
(1,1,1,-1)/2 rather than a positive incoherent mixture. -/
theorem quarterTalbot :
    ∀ m : Fin 4, copies m.val = doubled (root4 (m.val^3)) := by decide

/-- The four nonoverlapping normalized lobes each carry one
quarter of the original quadratic wave norm. -/
theorem splitEnergy (x : Rat) :
    3*(x/2)^2+(-x/2)^2=x^2 := by grind

end LQG.Canonical.CubicDustTensorAiryClock
