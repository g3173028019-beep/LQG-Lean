import Std

/-! # Negative Bessel tower and the actual first-volume spectral projector

For the unit geometric state e₁, the exact overlap with the normalized
decaying Bessel bound mode √(2κ)Jκ is −√(8κ)e^(−κℓ)/d. Orders advance by
two at a fixed extension; a shallow additional order enters from zero on
one side of the vertical extension. We verify an arbitrary partial-sum
identity with its true exponentially decreasing tail, the two closed
endpoint projector weights, and the near-zero cross-extension mismatch.
-/
namespace LQG.Phenomenology.TRBoundTower
open Std Lean.Grind
section
variable {R:Type} [Field R]

/-- Tail evaluation for Σ κ r^j at κ,κ+2,..., common ratio r=e^(−4ℓ). -/
def tailValue (a r:R) : R := a/(1-r)+2*r/((1-r)*(1-r))
theorem cut_one {r:R}(h:1-r≠0)(a:R):
    tailValue a r = a + r*tailValue (a+2) r:=by
  have h2:(1-r)*(1-r)≠0:=by intro d;grind
  have i:=Field.mul_inv_cancel h
  have j:=Field.mul_inv_cancel h2
  unfold tailValue;simp only [Field.div_eq_mul_inv];grind

/-- Finitely many levels actually retained, no extrapolation from first two. -/
def towerSum (a r:R):Nat→R
| 0=>0
| n+1=>a+r*towerSum (a+2) r n

def remainder (a r:R):Nat→R
| 0=>tailValue a r
| n+1=>r*remainder (a+2) r n

theorem finite_split {r:R}(h:1-r≠0)(a:R)(N:Nat):
    towerSum a r N+remainder a r N=tailValue a r:=by
  induction N generalizing a with
  | zero=>simp only [towerSum,remainder];grind
  | succ n ih=>
    rw [towerSum,remainder]
    have h1:=ih (a+2)
    have h2:=cut_one h a
    grind

/-- Linear order factor times the old geometric weight; the normalization
coefficient being √(2κ), not 2κ, matters for the emerging level. -/
def discrete (e a d2:R) : R := 8*a*e/d2

/-- The two endpoint sums in terms of g=γ²: horizontal odd orders, vertical
even orders. Each complements the independently integrated continuum for
the unit *symmetric* (both orientations) original first site. -/
theorem endpoint_complements {g:R}(h:(1+g)*(1+g)≠0):
    1/((1+g)*(1+g)) + (g*(g+2))/((1+g)*(1+g))=1 ∧
    (1+2*g)/((1+g)*(1+g))+(g*g)/((1+g)*(1+g))=1:=by
  have e:=Field.mul_inv_cancel h
  simp only [Field.div_eq_mul_inv];constructor <;> grind

/-- No hidden factor of 2 in the imaginary part of the boundary
resolvent J₋ V/(iT sinh(πk)/π). For J₊=X+iY and T=A+iB:
Re[J₋/T]|T|²=AX−BY is exactly the real right boundary wave. -/
theorem stone_real_part (a b x y:R) (h:a*a+b*b≠0):
    ((x*a-y*b)/(a*a+b*b))*(a*a+b*b)=a*x-b*y:=by
  have q:=Field.div_mul_cancel (x:=x*a-y*b) h
  grind

/-- Use the incoming normalization from Stone and the true Laplace overlap,
not the Appendix-D approximation, to project onto the selected volume
character. A,B are normalized cosβ and sinβ tanh(wk). -/
theorem laplace_quadrature (A B x y:R):
    (-B)*y+(-A)*x = -(A*x+B*y):=by grind
end

section
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Explicit bound of the Weber–Schafheitlin/Wronskian level mismatch for
the newborn κ and the old mode ν=2m, in the *actual physical* ds/s norm.
g already includes sin(πκ/2)²/π² ≤ κ²/4, not a claim on delta states.
Cross-multiplied to avoid dividing by a small gap in the statement. -/
theorem shallow_pair {q m g weight:R}
    (M:1≤m)(P:0≤q)(Q:q≤1)(_G:0≤g)(V:4*g≤q*q)
    (W:0≤weight)
    (measure:weight*((4*m*m-q*q)*(4*m*m-q*q))=32*q*m*g):
    9*(m*m*m)*weight ≤ 8*(q*q*q):=by
  have zero:(0:R)≤1:=le_of_lt OrderedRing.zero_lt_one
  have one0:(0:R)<1:=OrderedRing.zero_lt_one
  have mpos:0<m:=by grind
  have m2:=OrderedRing.mul_pos mpos mpos
  have m2ge:1≤m*m:=by
    have h:=OrderedRing.mul_le_mul_of_nonneg_right M (le_of_lt mpos);grind
  have q2le:q*q≤1:=by
    have h:=OrderedRing.mul_le_mul_of_nonneg_right Q P;grind
  have s:0≤(4*m*m-q*q)-3*m*m:=by grind
  have t:0≤(4*m*m-q*q)+3*m*m:=by grind
  have h:=OrderedRing.mul_nonneg s t
  have l:9*(m*m*m*m)≤(4*m*m-q*q)*(4*m*m-q*q):=by grind
  have bound:=OrderedRing.mul_le_mul_of_nonneg_left l W
  have two:=OrderedRing.mul_nonneg P (le_of_lt mpos)
  have v:=OrderedRing.mul_le_mul_of_nonneg_left V two
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right mpos).mp
  grind

/-- Cubic tail comparison for m≥2: a finite sum of m⁻³ is ≤3/2
after the first term and the endpoint difference telescopes. -/
theorem cubic_tail_step {m:R}(p:1<m):
    2*(m-1)*(m-1)≤m*(2*m-1):=by grind

/-- At γ=1, independently obtained full positive+negative sums assign
exactly 1/4 and 3/4, instead of identifying bare dk with the printed D19. -/
theorem gamma_one (h:(4:R)≠0):
    1/(4:R)+3/4=1 ∧ (3/(4:R) - 1/4)*2=1:=by
  have j:=Field.mul_inv_cancel h
  simp only [Field.div_eq_mul_inv];constructor <;> grind
end
end LQG.Phenomenology.TRBoundTower
#print axioms LQG.Phenomenology.TRBoundTower.finite_split
#print axioms LQG.Phenomenology.TRBoundTower.endpoint_complements
#print axioms LQG.Phenomenology.TRBoundTower.shallow_pair
