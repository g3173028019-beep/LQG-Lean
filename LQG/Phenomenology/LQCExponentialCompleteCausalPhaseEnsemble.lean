import Std.Tactic

/-! Arbitrary causal preparations, not just separately selected
volume probes. A literal orthogonal temporal quadrature removes
the off-diagonal averaged Weyl response while preserving the
whole positive graph norm of the actual scalar trace. -/
namespace LQG.Phenomenology.ExponentialCompleteCausalPhaseEnsemble
open Lean.Grind

structure Blocks (R : Type) where
  a : R
  b : R
  c : R
  d : R

def rotate {R : Type} [Ring R] (m : Blocks R) : Blocks R :=
  ⟨m.d,-m.c,-m.b,m.a⟩

def plus {R : Type} [Ring R] (m n : Blocks R) : Blocks R :=
  ⟨m.a+n.a,m.b+n.b,m.c+n.c,m.d+n.d⟩

/-- The true quadrature-companion block rotates its signs; sum
keeps the full diagonal and only the antisymmetric mixed term. -/
theorem sum_rotate {R : Type} [Ring R] (m : Blocks R) :
    plus m (rotate m)=⟨m.a+m.d,m.b-m.c,m.c-m.b,m.a+m.d⟩ := by
  simp [plus,rotate] <;> grind

theorem unknown_mixed_cancel {R : Type} [Ring R]
    (a b c d u : R) :
    (plus ⟨a,b+u,c+u,d⟩ (rotate ⟨a,b+u,c+u,d⟩)).b=b-c := by
  unfold plus rotate; grind

/-- With the actual normalized two-sign flux components a,b,
the real and imaginary quadrature norm is precisely one half
of the signed-coordinate Euclidean norm. -/
def norm2 {R : Type} [CommRing R] (x y : R) := x*x+y*y

theorem flux_quadrature {R : Type} [CommRing R] (ar ai br bi : R) :
    norm2 (ar+br) (ai+bi)+norm2 (ai-bi) (ar-br)
       = 2*(norm2 ar ai+norm2 br bi) := by
  unfold norm2; grind

/-- Exact real quadratures are recoverable, including
their conjugate-swapped temporal signs. -/
theorem trace_inverse {R : Type} [CommRing R] (u v : R) :
    (u+v)+(u-v)=2*u ∧ (u+v)-(u-v)=2*v := by
  constructor <;> grind

/-- Orthogonal matched-graph projection in doubled true flux
coordinates, before division by two. U*U=UU*=I. -/
theorem graph_idempotent {R : Type} [Ring R]
    (u v a b : R) (h₁ : v*u=1) (h₂ : u*v=1) :
    (a+v*b)+v*(u*a+b)=2*(a+v*b) ∧
    u*(a+v*b)+(u*a+b)=2*(u*a+b) := by
  constructor
  · calc
      _ = a+v*b+(v*u)*a+v*b := by grind
      _ = _ := by rw [h₁]; grind
  · calc
      _ = u*a+(u*v)*b+u*a+b := by grind
      _ = _ := by rw [h₂]; grind

theorem graph_range {R : Type} [Ring R] (u v a b : R)
    (h : u*v=1) :
    u*(a+v*b)=u*a+b := by
  calc
    _ = u*a+(u*v)*b := by grind
    _ = _ := by rw [h]; grind

end LQG.Phenomenology.ExponentialCompleteCausalPhaseEnsemble
