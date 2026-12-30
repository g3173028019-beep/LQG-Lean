import Std
/-! Stock-kernel algebra in the arbitrary finite-moment mLQC-I preparation.
The prescribed full negative-tower generating function A(u)=
u (u+x)^j/(1-u)^(j+2), j=2r, comes from a polynomial tape of degree j.
Its wall coordinate u=x(w−1)/(w+1) gives exactly w^j before dividing by
the Laguerre root w. A nonzero finite tape cannot cancel every wall order:
the two rationally reflected functions have disjoint poles 1,x².
One auxiliary finite sum controls interference of the two conjugate walls.
The analytic transfer and normalizable positive projection are separate.
-/
namespace LQG.Phenomenology.TRArbitraryMoment
open Std Lean.Grind
variable {R:Type} [Field R]

theorem wall_transform (x w:R) (j:Nat):
    let U:=x*(w-1)
    let V:=w+1
    U*(U+x*V)^j*V=x*(w*w-1)*(2*x)^j*w^j ∧
    (V-U)^(j+2)=((1-x)*w+(1+x))^(j+2):=by
  dsimp only
  have eq:x*(w-1)+x*(w+1)=(2*x)*w:=by grind
  have den:(w+1)-x*(w-1)=(1-x)*w+(1+x):=by grind
  rw [eq,CommSemiring.mul_pow,den];exact ⟨by grind,rfl⟩

private theorem nonzero_power {y:R} (h:y≠0) (j:Nat):y^j≠0:=by
  induction j with
  | zero => rw [Semiring.pow_zero];grind
  | succ j ih =>
    rw [Semiring.pow_succ]
    intro bad
    grind

/-- Evaluate the twice-cleared reflected numerator at the *unreflected*
pole. Its reflected term still has the positive power (1−1)^(d+2). -/
theorem pole_separation {x top mirror:R}(order:Nat)
    (actual:top≠0)(distinct:1-x*x≠0):
    top*(1-x*x)^(order+2)+x*x*mirror*(1-1)^(order+2)≠0:=by
  have h:=nonzero_power distinct (order+2)
  have z:((1:R)-1)^(order+2)=0:=by
    rw [show (1:R)-1=0 by grind, Semiring.pow_succ];grind
  rw [z];intro bad;grind

/-- Finite geometric sums of e^{2inθ} are bounded off resonance.
The nonoscillatory term 2|A|² therefore cannot disappear in both walls'
combined, squared true lattice amplitudes. -/
def phaseSum (q:R):Nat→R
  | 0=>0
  | n+1=>phaseSum q n+q^n

theorem interference_partial (q:R) (n:Nat):
    (1-q)*phaseSum q n=1-q^n:=by
  induction n with
  | zero => rw [phaseSum,Semiring.pow_zero];grind
  | succ n ih =>
    rw [phaseSum,Semiring.pow_succ]
    grind

theorem interference_split {u v:R}(a b:R) (opposite:u*v=1):
    (a*u+b*v)*(a*u+b*v)=2*a*b+a*a*(u*u)+b*b*(v*v):=by grind

end LQG.Phenomenology.TRArbitraryMoment
#print axioms LQG.Phenomenology.TRArbitraryMoment.wall_transform
#print axioms LQG.Phenomenology.TRArbitraryMoment.pole_separation
#print axioms LQG.Phenomenology.TRArbitraryMoment.interference_partial
