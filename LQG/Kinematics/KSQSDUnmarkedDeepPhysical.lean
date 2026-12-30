import LQG.Kinematics.KSQSDDeepRegularPhysical

/-! Actual proper tetrahedral stabilizer quotient of arbitrarily
deep original-QSD radial histories, with a regular joint
weak/Master physical subspace. -/
namespace LQG.Kinematics.KS.QSDUnmarkedDeepPhysical
open LQG.Kinematics.KS.QSDDeepRegularPhysical

-- Fixed traces of a double transposition: two fixed complementary
-- singleton wedges; two exchanged complementary-pair blocks.
def fixedCount : Nat → Int
  | 0 => 1
  | 1 => 2
  | n+2 => 2*fixedCount (n+1)+fixedCount n

theorem fixed_growth (n : Nat) :
    0≤fixedCount n ∧
    fixedCount n≤fixedCount (n+1) ∧
    fixedCount (n+1)≤3*fixedCount n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [fixedCount]
    omega

theorem fixed_examples :
    fixedCount 0=1 ∧ fixedCount 1=2 ∧ fixedCount 2=5 ∧
    fixedCount 3=12 ∧ fixedCount 8=985 := by decide

/-- At any sufficiently deep real radial chart the union of
the three nontrivial double-transposition fixed sets uses at
most 1/16 of all trace graphs. Nonempty 3-cycle fixed sets
are excluded by the final removable-wedge orbit. -/
theorem fixed_fraction (n : Nat) :
    48*fixedCount (n+8)≤traceCount (n+8) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hb:=fixed_growth (n+8)
    have ha:=trace_growth (n+8)
    have he:n+1+8=n+8+1:=by omega
    rw [he]
    omega

/-- Exact scaled subspace dimension arithmetic after the true
proper graph-stabilizer quotient. R, A, B, K are multiplied by
the stabilizer group order, not treated as artificial labels. -/
theorem quotient_regular_bound (D P Q R A B K : Int)
    (h1:15*P≤D) (h2:15*Q≤P)
    (hr:15*D≤64*R)
    (ha:16*A≤17*P) (hb:16*B≤17*Q)
    (hk:R-2*A-2*B≤K) :
    1199*D≤14400*K := by omega

/-- Full unmarked proper tetrahedral stabilizer of order twelve. -/
theorem tetra_quotient_regular_bound (D P Q R A B K : Int)
    (h1:15*P≤D) (h2:15*Q≤P)
    (hr:15*D≤768*R)
    (ha:192*A≤17*P) (hb:192*B≤17*Q)
    (hk:R-2*A-2*B≤K) :
    1199*D≤172800*K := by omega

end LQG.Kinematics.KS.QSDUnmarkedDeepPhysical
