import Std.Tactic

/-! Exact contact algebra at the physical zero value of the full
negative exponential FLRW constraint. Hilbert-space limits and the
source construction are analytic and are recorded in the companion note. -/
namespace LQG.Phenomenology.ExponentialZeroGreenWard
open Lean.Grind

section Resolvent
variable {R : Type} [CommRing R]

/-- The real and imaginary numerators of E/(E+i ε). One input of
each mixed zero Green pairing lies in the relevant operator range. -/
theorem actual_range_resolvent (E t : R) :
    E*(E^2+t^2) = E*(E^2) - t*(-E*t) ∧
    t*E^2 + E*(-E*t) = 0 := by grind

/-- If h=A f, the own-extension Abel density numerator equals
ε E²: the gap from ε times the free denominator is the positive
cubic ε³. No positive continuous physical norm is inferred. -/
theorem range_abel_gap (E t : R) :
    t*(E^2+t^2)-t*E^2=t^3 := by grind

/-- L is the common-slab mixed zero-response difference. Ps and Pc
are the two *cross* zero-mode projection pairings, not Green residues. -/
theorem zero_ward (s c L sham cosh ps pc : R)
    (hs : s=sham-ps) (hc : c=cosh-pc) (hl : L=s-c) :
    L+ps-pc=sham-cosh := by grind

/-- An individual diagonal contact channel survives when its two
cross-projection contributions agree. -/
theorem equal_projection_contact (L ps pc a d n : R)
    (hw : L+ps-pc=a*d*n) (he : ps=pc) : L=a*d*n := by grind
end Resolvent

section Projectors
variable {V : Type} [CommRing V]

/-- Only the additive group is used below; P and Q need not commute. -/
def difference (P Q : V → V) (x : V) : V := Q x-P x

/-- The square of the difference of two idempotents commutes with
the first idempotent. Orthogonal projection then splits the whole
finite-dimensional *difference* range, not two copies of that range. -/
theorem square_commutes (P Q : V → V)
    (sp : ∀x y, P (x-y)=P x-P y) (sq : ∀x y, Q (x-y)=Q x-Q y)
    (pp : ∀x, P (P x)=P x) (qq : ∀x, Q (Q x)=Q x) (x : V) :
    P (difference P Q (difference P Q x))=
      difference P Q (difference P Q (P x)) := by
  simp only [difference,sp,sq,pp,qq] <;> grind

/-- The two correction factors land in complementary P and 1−P
subspaces of the projection-difference range. -/
theorem complementary_defects (P Q : V → V)
    (sp : ∀x y, P (x-y)=P x-P y) (pp : ∀x, P (P x)=P x) (x : V) :
    difference P Q x-P (difference P Q x)=Q x-P (Q x) ∧
    -(P (difference P Q x))=P (x-Q x) := by
  simp only [difference,sp,pp] <;> grind
end Projectors

section Compression
variable {R I : Type} [CommRing R]

/-- For any finite list of distinct, positive volume channels, the
joint mixed-response/projection readout is injective. In particular
no actual zero Green cancellation is possible on their common null
space. Upper rank costs are supplied by the complementary defects. -/
theorem joint_readout_injective (w z : I → R)
    (hz : ∀ i, z i*w i=1)
    (G A B : (I → R) → I → R)
    (h : ∀ v i, G v i+A v i+B v i=w i*v i)
    (x y : I → R) (hg : G x=G y) (ha : A x=A y) (hb : B x=B y) :
    x=y := by
  funext i
  have hx := h x i
  have hy := h y i
  have eg := congrFun hg i
  have ea := congrFun ha i
  have eb := congrFun hb i
  have eq : w i * x i = w i * y i := by grind
  have scaled := congrArg (fun t => z i * t) eq
  have unit := hz i
  grind
end Compression
end LQG.Phenomenology.ExponentialZeroGreenWard
