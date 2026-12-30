import Std

namespace LQG.Canonical.CubicDustThermalLambdaCrossover

/-- Bilinear matrix entry for signed scalar Gram minus the vector Gram.
The two columns are independent; no commutation of the input words. -/
structure PrimitiveRow where
  cx : Rat
  cy : Rat
  vx : Rat
  vy : Rat
  dx : Rat
  dy : Rat

def gram (alpha q k : Rat) (p : PrimitiveRow) : Rat :=
  (q*p.cx+k*p.vx)*(q*p.cy+k*p.vy)-alpha*q^2*p.dx*p.dy

def dotRows (f : PrimitiveRow → Rat) : List PrimitiveRow → Rat
  | [] => 0
  | p::ps => f p + dotRows f ps

/-- For q=sqrt(b), k=lambda/sqrt(b), the limiting thermal primitive
and the two coefficients of its deviation are full polarized entries. -/
theorem scaledGram (a q k : Rat) (ps : List PrimitiveRow) :
    dotRows (gram a q k) ps =
      k^2*dotRows (fun p => p.vx*p.vy) ps +
      q*k*dotRows (fun p => p.cx*p.vy+p.vx*p.cy) ps +
      q^2*dotRows (fun p => p.cx*p.cy-a*p.dx*p.dy) ps := by
  induction ps with
  | nil => simp [dotRows] <;> grind
  | cons p ps ih =>
    simp only [dotRows, gram] at ih ⊢
    grind

def charged (eta k shape x : Rat) : Rat :=
  eta*x^2+k*shape*x^3

/-- Under b -> s² b with physical lambda frozen the effective volume
cost changes from s*k to k after the radial momentum dilation. -/
theorem frozenTemperature (s eta k v x : Rat) :
    s^2*charged eta (s*k) v x = charged eta k v (s*x) := by
  unfold charged
  grind

/-- The radial virial eta<a>+(3/2)k<v>=d implies the true total thermal
energy and the dust part separately; no commutator is set to zero. -/
theorem virialEnergy (eta k a v d : Rat)
    (h : 2*eta*a+3*k*v=2*d) :
    2*(eta*a+k*v)=2*d-k*v ∧ 2*(d-eta*a)=3*k*v := by
  constructor <;> grind

/-- Spectral-window decision rule on two normalized preparations:
one detector with rejection alpha and false acceptance beta bounds
the total-variation/trace-distance discrimination from below. -/
theorem twoOutcome (p q a b : Rat)
    (hp : 1-p ≤ a) (hq : q ≤ b) :
    (p-q)+((1-q)-(1-p)) ≥ 2*(1-a-b) := by grind

end LQG.Canonical.CubicDustThermalLambdaCrossover
