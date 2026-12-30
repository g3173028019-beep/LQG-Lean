import Std
namespace LQG.Canonical.CubicDustLorentzStencil
def t (k : Int) : Int := if k = 0 then 2 else if k = 1 then 1 else if k = -1 then 1 else 0
def s (k : Int) : Int := if k = 1 then 1 else if k = -1 then -1 else 0
def t2 (k : Int) : Int := t (k-1)+2*t k+t (k+1)
def ts (k : Int) : Int := t (k-1)-t (k+1)
def t2s (k : Int) : Int := t2 (k-1)-t2 (k+1)
def numerator (x y z : Int) : Int := t x*(s y*t2s z-t2s y*s z)-t2 x*(s y*ts z-ts y*s z)
theorem long_edge : numerator 0 1 3 = 2 := by decide
theorem long_edge_neighbor : numerator 1 1 3 = 1 := by decide
theorem interchange (x y z : Int) : numerator x y z = -numerator x z y := by unfold numerator; grind
end LQG.Canonical.CubicDustLorentzStencil
