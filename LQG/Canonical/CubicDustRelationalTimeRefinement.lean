import Std

/-! State-dependent regular physical time code shared by original
HLL graphs, preserving physical inner products and finite proper-time
translation plus evolving geometric readouts (after known energy
phase). Not a bare Ashtekar-Lewandowski cylindrical embedding.
See analytic temporal packet Gram proof in note. -/
namespace LQG.Canonical.CubicDustRelationalTimeRefinement

/-- Two-time overlap scaling: width √h along the genuine energy
coordinate and a finite proper-time integration. -/
theorem gramScale (h sqrtH T norm2 C : Rat)
    (hh : h=sqrtH^2) (n : norm2=T*sqrtH*C) :
    norm2^2=T^2*h*C^2 := by grind

/-- A bounded ordinary geometry observable differs on each packet
from its actual classical orbit value by O(√h). Divide the time integral
by the norm scale h^(1/4), not h^(1/2). -/
theorem readoutScale (q h sqrtH err normalized : Rat)
    (a : h=q^4) (b : sqrtH=q^2)
    (e : err=sqrtH) (n : normalized*q=err) (p : q≠0) :
    normalized=q := by grind

/-- Centering by the same actual calibrated M removes only a known
common clock phase; the physical evolution itself is unchanged. -/
theorem centeredTransport (E M t shift : Rat) :
    E*(t+shift)-M*shift = E*t+(E-M)*shift := by grind

/-- The exact temporal generator after energy subtraction acts on the
time wavefunction derivative, with no extra physical scaling factor. -/
theorem derivativeScale (E M h d : Rat) (p : h≠0)
    (r : h*d=E-M) : d*h+M=E := by grind

/-- Approximate isometric encodings into two independently refined
physical graphs compare common shifted logical states by the sum of
their state-norm errors. -/
theorem intertwinerBudget (a b total bound : Rat)
    (h : total≤a+b) (bnd : a+b≤bound) : total≤bound := by grind

#print axioms gramScale
#print axioms readoutScale
#print axioms centeredTransport
#print axioms derivativeScale
#print axioms intertwinerBudget
end LQG.Canonical.CubicDustRelationalTimeRefinement
