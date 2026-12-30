import Std

/-! # Angular current of the two actual TR reflection factors

The archived positive-energy matching gives U=(r+q)/(1+qr),
r=c+is with c²+s²=1, q=exp(−πk).  This leaf computes the signed angular
current of the numerator minus that of the denominator along dq/dk=−πq.
It works over every ordered field admitting the actual real specialization;
there are no calculus, Lebesgue or spatial-basis assumptions in the algebra.

The field operations are imported from stock Lean to allow independent
checking even when the large analysis library is not available. -/
namespace LQG.Phenomenology.TRDelayCore
open Lean.Grind
open Std

section Algebra
variable {R : Type} [Field R]

def flux (x y dx dy : R) : R := x*dy-y*dx
def mag (x y:R):R:=x*x+y*y
def den (c q:R):R:=1+2*q*c+q*q

/-- Cross product of a factor with its derivative divided by squared modulus
is its local angular derivative, with no branch of the complex logarithm. -/
def argumentRate (x y dx dy:R):R:=flux x y dx dy / mag x y

/-- Evaluate on the two complex factors and their actual tangent vectors. -/
def reflectedRate (c s q qdot:R) : R :=
  argumentRate (c+q) s qdot 0 - argumentRate (1+q*c) (q*s) (qdot*c) (qdot*s)

theorem both_norms {c s:R} (unit:c*c+s*s=1) (q:R):
    mag (c+q) s=den c q ∧ mag (1+q*c) (q*s)=den c q :=by
  constructor <;> unfold mag den <;> grind

theorem angular_delay {c s:R}(unit:c*c+s*s=1)(q pi:R):
    reflectedRate c s q (-pi*q)=(2*pi*q*s)/den c q:=by
  obtain ⟨a,b⟩:=both_norms unit q
  unfold reflectedRate argumentRate
  rw [a,b]
  unfold flux
  simp only [Field.div_eq_mul_inv]
  grind

/-- Exact perfect square controlling the optimal envelope; its zero determines
which extension attains the extremal signed delay at the specified momentum. -/
theorem envelope_identity {c s:R} (unit:c*c+s*s=1) (q:R):
    den c q*den c q-(1-q*q)*(1-q*q)*s*s =
      ((1+q*q)*c+2*q)*((1+q*q)*c+2*q) :=by
  unfold den;grind

/-- Saturating polarizations (two signs for s) are actual unit complex
parameters for U, not roots of an optimization problem outside the circle. -/
theorem optimal_unit (q:R)(h:1+q*q≠0):
    let c:=(-2*q)/(1+q*q)
    let s:=(1-q*q)/(1+q*q)
    c*c+s*s=1 ∧ (1+q*q)*c+2*q=0:=by
  dsimp only
  have J:=Field.mul_inv_cancel h
  simp only [Field.div_eq_mul_inv]
  constructor <;> grind

end Algebra

section Ordered
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sharp_squared_envelope {c s:R} (unit:c*c+s*s=1) (q:R):
    (1-q*q)*(1-q*q)*s*s ≤ den c q*den c q:=by
  have E:=envelope_identity unit q
  have P:=OrderedRing.sq_nonneg (a:=(1+q*q)*c+2*q)
  rw [Semiring.pow_two] at P
  grind

end Ordered
end LQG.Phenomenology.TRDelayCore
#print axioms LQG.Phenomenology.TRDelayCore.angular_delay
#print axioms LQG.Phenomenology.TRDelayCore.sharp_squared_envelope
#print axioms LQG.Phenomenology.TRDelayCore.optimal_unit
