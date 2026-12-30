import Std

/-! Finite endpoint, Cauchy and Hardy algebra for the proper-time velocity
law of a bounded-energy material-area observable. Functional calculus,
the free propagation and the endpoint Sobolev domain are analytical. -/
namespace LQG.Canonical.CubicDustFiniteMassAreaVelocity

/-- The one-cell massive hyperbola along one material kick has two roots.
If the lower endpoint is closer, the derivative bound needs no equality
of slopes at the two endpoints. -/
theorem intervalNumerator (l r : Rat) (hl : 0≤l) (hlr : l≤r) :
    (r-l)*(r-l) ≤ r*(r+l) := by
  have hp := Lean.Grind.OrderedRing.mul_nonneg hl (show 0≤3*r-l by grind)
  grind

/-- The reverse endpoint when r≤l. -/
theorem intervalNumeratorReverse (l r : Rat) (hr : 0≤r) (hrl : r≤l) :
    (l-r)*(l-r) ≤ l*(l+r) := intervalNumerator r l hr hrl

/-- An affine line d+t*u in the charge ball has the factored radicand
used in the collision estimate (cleared scalar denominator convention). -/
theorem cutBallLine (a b t c e2 p2 pu u2 : Rat)
    (hc : c=u2) (h0 : -c*a*b=e2-p2) (h1 : c*(a+b) = -2*pu) :
    e2-(p2+2*t*pu+t*t*u2) = c*(t-a)*(b-t) := by
  have h := congrArg (fun x : Rat => t*x) h1
  grind

/-- Exact finite-Cauchy step for summing local square-root slope bounds. -/
structure G where
  a : Rat
  b : Rat
  c : Rat

private def gram : List (Rat × Rat) → G
  | [] => ⟨0,0,0⟩
  | (x,y)::ps =>
    let g:=gram ps
    ⟨g.a+x*x,g.b+y*y,g.c+x*y⟩

private def cross (x y : Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (u,v)::ps => (x*v-y*u)^2+cross x y ps

private theorem crossFormula (x y : Rat) (ps : List (Rat × Rat)) :
    cross x y ps=x*x*(gram ps).b-2*x*y*(gram ps).c+y*y*(gram ps).a := by
  induction ps with
  | nil => simp [cross,gram]; grind
  | cons p ps ih => obtain ⟨u,v⟩ := p; simp [cross,gram] <;> grind

private theorem crossPos (x y : Rat) (ps : List (Rat × Rat)) : 0 ≤ cross x y ps := by
  induction ps with
  | nil => simp [cross]
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    have h : 0 ≤ (x*v-y*u)^2 := Lean.Grind.OrderedRing.sq_nonneg
    simp only [cross]; grind

theorem finiteMassSlope (ps : List (Rat × Rat)) :
    (gram ps).c*(gram ps).c ≤ (gram ps).a*(gram ps).b := by
  induction ps with
  | nil => simp [gram]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have hp := crossPos x y ps
    have he := crossFormula x y ps
    simp only [gram]; grind

/-- The integrated-by-parts endpoint estimate I ≤ 2 sqrt(I K) implies
the sharp Hardy constant 4. No boundary value at the midpoint is used. -/
theorem hardyClosure (i k : Rat) (_hi : 0≤i) (hk : 0≤k)
    (h : i*i ≤ 4*i*k) : i≤4*k := by
  by_cases ha : i≤4*k
  · exact ha
  · have b : 0<i-4*k := by grind
    have c : 0<i := by grind
    have hbad := Lean.Grind.OrderedRing.mul_pos c b
    grind

end LQG.Canonical.CubicDustFiniteMassAreaVelocity
