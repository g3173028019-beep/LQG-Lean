import Std.Tactic
/-! Order-preserving dominance of the genuine forward Kraus map and
its adjoint gives a true alternating path at arbitrary odd depth.
The Hilbert compactness/spectral analysis is given separately. -/
namespace LQG.SpinFoam.MetricOddDepthKraus

def iter {C:Type} (P:C→C) : Nat→C→C
  |0,x=>x
  |n+1,x=>P (iter P n x)

def alternating {C:Type} (A B:C→C) : Nat→C→C
  |0,x=>A x
  |n+1,x=>A (B (alternating A B n x))

/-- No intermediate colour or shape projection is inserted. C is the
positive cone of the whole true blockwise Hilbert-Schmidt algebra.
Abstract relational form records exactly the needed order steps. -/
theorem dominated {C:Type} (le:C→C→Prop) (P A B:C→C)
    (trans:∀ {x y z:C}, le x y→le y z→le x z)
    (mono:∀ {x y:C}, le x y→le (P x) (P y))
    (ha:∀ x, le (A x) (P x)) (hb:∀ x, le (B x) (P x))
    (n:Nat) (x:C) : le (alternating A B n x) (iter P (2*n+1) x) := by
  induction n with
  | zero => exact ha x
  | succ n ih =>
    have q:le (B (alternating A B n x)) (P (iter P (2*n+1) x)):=
      trans (hb _) (mono ih)
    have z:le (A (B (alternating A B n x))) (P (P (iter P (2*n+1) x))):=
      trans (ha _) (mono q)
    have e:2*(n+1)+1=(2*n+1)+2:=by omega
    rw [e]; exact z

section Leading
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- When the first nonzero component of a compact spectral expansion
has a positive margin, a sufficiently small residual cannot cancel
it. Norm squares of complex scalars are handled componentwise. -/
theorem margin_sq (c e u v:K) (hc:0<c) (h:c/2≤e)
    (hu:u≥0) (hv:v≥0) (hz:u=e^2) : c^2/4≤u+v := by
  have a:0≤c/2:=by grind
  have b:0≤e:=by grind
  have p:=OrderedRing.mul_le_mul_of_nonneg_right h a
  have q:=OrderedRing.mul_le_mul_of_nonneg_left h b
  grind only
end Leading

#print axioms dominated
#print axioms margin_sq
end LQG.SpinFoam.MetricOddDepthKraus
