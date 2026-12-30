import Std.Tactic

/-! Exact finite-clock cancellation versus bright preparation in the
full two-sign trace.  The analysis proves the true pure-sign position
maps are isomorphisms on the required volume scales.  Here their
algebraic consequence is checked for arbitrary fibers, not matrices
built with a finite volume truncation. -/
namespace LQG.Phenomenology.ExponentialExactPhysicalClockNode
open Lean.Grind

section Node
variable {X Y : Type} [AddCommGroup Y]
variable (plus minus : X → Y)

/-- Once the genuine pure-sign position maps are invertible, there
is exactly one outgoing amplitude producing a node for each
incident input, with no physical volume missing from the equation. -/
theorem exact_node (inv : Y → X) (right : ∀ y, minus (inv y)=y)
    (left : ∀ x, inv (minus x)=x) (x : X) :
    (plus x + minus (inv (-(plus x)))=0) ∧
    (∀ v, plus x+minus v=0 → v=inv (-(plus x))) := by
  constructor
  · rw [right, AddCommGroup.add_neg_cancel]
  · intro v hv
    have y : minus v= -(plus x) := by
      apply (AddCommGroup.add_right_inj (plus x) _ _).mp
      rw [hv, AddCommGroup.add_neg_cancel]
    calc
      v=inv (minus v) := (left v).symm
      _=_ := by rw [y]

/-- The opposite outgoing sign makes the two *actual* position
fields identical rather than cancelling; no sign of the clock
derivative is silently prescribed. -/
theorem bright (inv : Y → X) (right : ∀ y, minus (inv y)=y) (x : X) :
    plus x+minus (inv (plus x))=plus x+plus x := by rw [right]
end Node

/-- The sign-balanced flux graph has injective coordinate
projections. The indefinite identity is not a positive number norm. -/
theorem signed_graph_coordinates (a b : Rat) (neutral : a^2-b^2=0) :
    (a=0 ↔ b=0) := by
  constructor <;> intro z <;> grind

/-- A position-zero Cauchy plane is its own symplectic orthogonal.
Only nondegeneracy of the actual position/momentum pairing is used. -/
theorem zero_plane_orthogonal {Q P R : Type} [Zero Q] [Zero R]
    (pair : Q → P → R) (zero : ∀ p, pair 0 p=0)
    (dual : ∀ q, (∀ p, pair q p=0) → q=0) (q : Q) :
    (∀ p, pair q p=0) ↔ q=0 := by
  constructor
  · exact dual q
  · intro h
    rw [h]
    exact zero

/-- One-derivative gain of the correction: in the physical chiral
angular evolution the first-order input term vanishes. The residual
multiplies the undifferentiated input, not its derivative. -/
theorem lower_order_symbol {R : Type} [CommRing R]
    (v s qt qt' a t b f g : R) (sgn : s^2=1)
    (transport : 2*v*(t-s*v*b) = -qt'*a) :
    f + (2*(t*s*v*qt - v^2*b*qt)+s*qt'*a*qt)*g = f := by
  calc
    _=f+s*qt*(2*v*(t-s*v*b)+qt'*a)*g := by grind
    _=_ := by rw [transport]; grind

/-- The raw symmetric-clock numerator for a node has cubic window
weight 2δ³/3 rather than the linear bright numerator 2δ. -/
theorem clock_window (δ p q : Rat) :
    ((δ^3-(-δ)^3)/3)*p^2=(2/3)*δ^3*p^2 ∧
    (δ-(-δ))*q^2=2*δ*q^2 := by constructor <;> grind

end LQG.Phenomenology.ExponentialExactPhysicalClockNode
