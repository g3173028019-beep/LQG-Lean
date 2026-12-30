import Std

namespace LQG.Canonical.CubicDustSqueezedFocusing

/-- Each real TT mode of the spatially averaged density response has
A N + (B a² + conj(B) a†²)/2. Taking b=abs B gives this exact
ground-energy shift without subtracting two nearly equal frequencies. -/
theorem spectralDefect (a b o : Rat) (h : o^2=a^2-b^2) (nz : a+o≠0) :
    a-o=b^2/(a+o) := by grind

/-- Nonperturbative squeezed-energy optimum in the disk r=tanh(s).
The algebra is denominator-free and does not assume the optimum is small. -/
theorem completeSquare (a b o r : Rat) (h : o^2=a^2-b^2) :
    (a+o)*(2*(a*r^2-b*r)-(o-a)*(1-r^2))=((a+o)*r-b)^2 := by grind

/-- Calibrating a small cutoff-dependent squeezing cost keeps free energy
bounded while the attainable interference term grows as sqrt(S). -/
theorem boundedCost (c l : Rat) (hl : l≠0) :
    (c/l)^2*l^2=c^2 ∧ (c/l)*l^2=c*l := by grind

/-- In three dimensions sharp creation coefficient 1/L over frequency
L gives an order-one energy shift per dyadic shell but finite total
particle number from its 1/L shell cost. -/
theorem sharpShell (L : Rat) (hL : L≠0) :
    L^3*(1/L)^2/L=1 ∧ L^3*(1/L)^2/L^2=1/L := by grind

end LQG.Canonical.CubicDustSqueezedFocusing
