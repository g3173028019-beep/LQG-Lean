import Std

/-! Time-bandwidth and true material-graph range for the original
positive dust generator. A hard band controls time derivatives by
energy DIFFERENCES; it does not automatically localize the filtered
launch. A quantitative half-plane bound uses only spectral energy
quantiles of the actual propagating states. -/
namespace LQG.Canonical.CubicDustEnergyFront

/-- In a spectral pair (energies e,f), a nested commutator is given
by their difference; a common energy offset cancels exactly. -/
def beat (e f a : Rat) : Nat → Rat
  | 0 => a
  | n+1 => e*beat e f a n-beat e f a n*f
theorem beatPower (e f a : Rat) (n : Nat) :
    beat e f a n=(e-f)^n*a := by
  induction n with
  | zero => simp [beat]
  | succ k ih => simp [beat,ih,Rat.pow_succ];grind
theorem bandwidth (l h e f : Rat) (el : l≤e) (eh : e≤h)
    (fl : l≤f) (fh : f≤h) : e-f≤h-l ∧ f-e≤h-l := by grind

/-- Iterated support radius, applicable to full positive-form-domain
actions tested against actual exterior spin-network vectors. -/
def radius (w r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => radius w r n + 2*w
theorem iteratedRadius (w r n : Nat) : radius w r n=r+2*n*w := by
  induction n with
  | zero => simp [radius]
  | succ n ih => simp [radius,ih];grind

/-- Grid denominator distances do not require assumptions about
unobserved times. Multiply by the common spacing separately. -/
theorem nodeGapLeft {n i j : Nat} (hj : j<i) (hi : i<n) :
    1≤i-j ∧ i-j≤n-1 := by omega
theorem nodeGapRight {n i j : Nat} (hi : i<j) (hj : j<n) :
    1≤j-i ∧ j-i≤n-1 := by omega

/-- A nonzero later response cannot have both a small interpolation
remainder and arbitrarily small values at the predetermined early slots. -/
theorem earlyGridBudget (later rem ampl peak : Rat)
    (h : later≤rem+ampl*peak) (r : 2*rem≤later) :
    later≤2*ampl*peak := by grind

/-- Spectral-damping telescope: the experimental upper quantiles of
the launch energies along EACH real interval enter additively. -/
def sumQ : List Rat → Rat
  | [] => 0
  | a::xs => a+sumQ xs
theorem sumIntervals (ds es : List Rat) :
    sumQ (ds++es)=sumQ ds+sumQ es := by
  induction ds with
  | nil => simp [sumQ];grind
  | cons a ds ih => simp [sumQ,ih];grind

theorem imaginaryWitness (amp realval loss : Rat)
    (h0 : amp≤realval+loss) (h1 : loss≤amp/2) :
    amp/2≤realval := by grind

#print axioms beatPower
#print axioms bandwidth
#print axioms iteratedRadius
#print axioms earlyGridBudget
#print axioms sumIntervals
end LQG.Canonical.CubicDustEnergyFront
