import LQG.Phenomenology.ThiemannDelayAlgebra

/-! # Sharp extension-uniform contrast on a band of matched TR modes

For u=cot β, t=tanh(πk/2), the phase on the actual reflected outer
channel equals (u+it)/(u−it).  Horizontal β has constant transfer and
is treated separately in the analytic specialization.  The result below
controls any positive normalized average over a≤t≤b, not just differences
between two chosen eigenvalues.  No assumption of phase incoherence:
the probability tested is 1−|⟨f,Uf⟩|², not an average of phase distances. -/
namespace LQG.Phenomenology.TRVisibility
open Lean.Grind Std

variable {R : Type} [Field R]
def d (u t:R) := u*u+t*t
def phR (u t:R):R:=(u*u-t*t)/d u t
def phI (u t:R):R:=(2*u*t)/d u t
def hx (u a b:R):=u*u-a*b
def hy (u a b:R):=u*(a+b)
def base (u a b:R):=u*u+a*b

theorem chord_cert (u a b t:R)(nz:d u t≠0):
    (hx u a b*phR u t+hy u a b*phI u t-base u a b)*d u t
      =2*u*u*(t-a)*(b-t):=by
  have J:=Field.mul_inv_cancel nz
  simp only [phR,phI,Field.div_eq_mul_inv]
  unfold hx hy base d at *;grind

theorem axis_sq (u a b:R):
    hx u a b*hx u a b+hy u a b*hy u a b=d u a*d u b:=by
  unfold hx hy d;grind

theorem sharp_geometry (u a b:R):
    base u a b*base u a b*(a+b)*(a+b)-4*a*b*(d u a*d u b)=
    (b-a)*(b-a)*(u*u-a*b)*(u*u-a*b):=by unfold base d;grind

theorem cauchy_identity (h j x y:R):
    (h*h+j*j)*(x*x+y*y)-(h*x+j*y)*(h*x+j*y)=(h*y-j*x)*(h*y-j*x):=by grind

section Ordered
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sq_nn (t:R):0≤t*t:=by simpa only [Semiring.pow_two] using OrderedRing.sq_nonneg (a:=t)
theorem d_pos (u:R){t:R}(p:0<t):0<d u t:=by
  have A:=sq_nn u;have B:=OrderedRing.mul_pos p p;unfold d;grind

theorem phased_halfplane {a b t:R}(u:R)(h:0<a)(at':a≤t)(tb:t≤b):
    base u a b≤hx u a b*phR u t+hy u a b*phI u t:=by
  have pos:=d_pos u (Preorder.lt_of_lt_of_le h at')
  have cert:=chord_cert u a b t (Preorder.ne_of_gt pos)
  have A:0≤t-a:=by grind
  have B:0≤b-t:=by grind
  have N:=OrderedRing.mul_nonneg (sq_nn u) (OrderedRing.mul_nonneg A B)
  have J:0≤(hx u a b*phR u t+hy u a b*phI u t-base u a b)*d u t:=by grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  grind

/-- The integrability predicate is explicit: the expectation need not be
additive on arbitrary nonintegrable representatives. -/
structure State (X R:Type) [Field R] [LE R] where
  admissible : (X→R)→Prop
  avg : (X→R)→R
  linearDom : ∀{f g}, admissible f → admissible g → ∀(c e:R),admissible (fun x=>c*f x+e*g x)
  linear : ∀{f g},admissible f → admissible g → ∀(c e:R), avg (fun x=>c*f x+e*g x)=c*avg f+e*avg g
  lower : ∀{f c},admissible f → (∀x,c≤f x) → c≤avg f

/-- Contraction of the proven half-plane bound into an actual fidelity bound.
Taking avg to be finite weighted sums or normalized Born integration is
the only property of the physical packet required here. -/
theorem packet_fidelity {X:Type}(A:State X R)(u a b:R)(H:0<a)(ab:a≤b)
    (t:X→R)(window:∀x,a≤t x ∧ t x≤b)
    (realInt:A.admissible (fun x=>phR u (t x)))(imagInt:A.admissible (fun x=>phI u (t x))):
    let x:=A.avg fun k=>phR u (t k)
    let y:=A.avg fun k=>phI u (t k)
    4*a*b≤(a+b)*(a+b)*(x*x+y*y):=by
  let x:=A.avg fun k=>phR u (t k); let y:=A.avg fun k=>phI u (t k)
  let h:=hx u a b;let j:=hy u a b;let c:=base u a b
  have L:=A.lower (A.linearDom realInt imagInt h j) (fun k=>phased_halfplane u H (window k).1 (window k).2)
  rw [A.linear realInt imagInt] at L
  change c≤h*x+j*y at L
  have B:=Preorder.lt_of_lt_of_le H ab
  have CP:0<c:=by have :=sq_nn u;have :=OrderedRing.mul_pos H B;dsimp [c,base];grind
  have LR:0≤h*x+j*y+c:=by grind
  have dP:0≤h*x+j*y-c:=by grind
  have MM:=OrderedRing.mul_nonneg dP LR
  have D:0≤(h*y-j*x)*(h*y-j*x):=sq_nn _
  have axis:h*h+j*j=d u a*d u b:=axis_sq ..
  have W:=cauchy_identity h j x y
  have F:c*c≤(d u a*d u b)*(x*x+y*y):=by rw [←axis]; grind
  have P:=sharp_geometry u a b
  have z:=OrderedRing.mul_nonneg (sq_nn (b-a)) (sq_nn (u*u-a*b))
  have G:4*a*b*(d u a*d u b)≤c*c*(a+b)*(a+b):=by dsimp [c];grind
  have S:=OrderedRing.mul_le_mul_of_nonneg_right F (sq_nn (a+b))
  have pos:=OrderedRing.mul_pos (d_pos u H) (d_pos u B)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  change _ ≤ (a+b)*(a+b)*(x*x+y*y)*(d u a*d u b)
  grind

end Ordered
end LQG.Phenomenology.TRVisibility
#print axioms LQG.Phenomenology.TRVisibility.packet_fidelity
