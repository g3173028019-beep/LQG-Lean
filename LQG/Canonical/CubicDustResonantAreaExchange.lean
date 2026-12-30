import Std

namespace LQG.Canonical.CubicDustResonantAreaExchange

inductive Axis | x | y | z deriving DecidableEq
structure Mode where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def site (a : Axis) (s : Int) : Mode :=
  match a with
  | .x => ⟨s,0,0⟩
  | .y => ⟨0,s,0⟩
  | .z => ⟨0,0,s⟩

def plus (a b : Mode) : Mode := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
abbrev Series := List (Mode × Int)
def sine (a : Axis) : Series := [(site a 1,1),(site a (-1),-1)]
def cosine (a : Axis) : Series := [(site a 1,1),(site a (-1),1)]

def conv (a b : Series) : Series :=
  a.flatMap fun u => b.map fun v => (plus u.1 v.1,u.2*v.2)

def coeff (m : Mode) : Series → Int
  | [] => 0
  | u::us => (if u.1=m then u.2 else 0)+coeff m us

def lor (i j k : Axis) : Series :=
  conv (conv (sine i) (sine j))
    (conv (cosine j ++ cosine k) (cosine i ++ cosine k))

def m : Mode := ⟨1,1,-2⟩

/- Sine numerators carry a common minus in their true product.
The full z-doubled Lorentzian coefficient has one negative and two
positive face-pair contributions after that physical minus. -/
set_option maxRecDepth 5000 in
theorem threeLorentzCoefficients :
    coeff m (lor .x .y .z)=1 ∧ coeff m (lor .x .z .y)= -1 ∧
    coeff m (lor .y .z .x)= -1 := by decide +kernel

theorem noEuclideanHarmonic :
    coeff m (conv (sine .x) (sine .y))=0 ∧
    coeff m (conv (sine .x) (sine .z))=0 ∧
    coeff m (conv (sine .y) (sine .z))=0 := by decide +kernel

/-- On the actual frequency resonance the potential cancellation is
incomplete; the residue is exactly p1*p2. -/
theorem survivesResonance (p q r : Rat) (h : r*(p+q)=2*p*q) :
    r*(p+q)-p*q=p*q := by grind

/-- Both total face area and the leading volume action balance. -/
theorem balancedExchange (x a b c : Rat) (h : a+b=2*c) :
    x+x-2*x=0 ∧ a*x+b*x-c*(2*x)=0 := by
  constructor
  · grind
  · calc
      _ = (a+b-2*c)*x := by grind
      _ = 0 := by rw [h]; grind

end LQG.Canonical.CubicDustResonantAreaExchange
