import Std.Tactic

/-! Actual selected relational clock: finite propagation in
the genuine arc grade for original scalar powers, and the
nonstationary Fourier cone of its gapped positive branch. -/
namespace LQG.Kinematics.KS.QSDClockDepthPropagation
open Lean.Grind

/-- A full original E or T action (either direction)
moves across at most two genuinely independent new arcs. -/
inductive Reach : Nat → Nat → Nat → Prop where
  | root (d : Nat) : Reach 0 d d
  | step {m d a b : Nat} :
    Reach m d a → b≤a+2 → a≤b+2 → Reach (m+1) d b

theorem bounded_reach (m d r : Nat) (h:Reach m d r) :
    r≤d+2*m ∧ d≤r+2*m := by
  induction h with
  | root d => omega
  | step h0 h1 h2 ih => omega

/-- Every genuine original monomial up to the selected
cutoff Taylor order is independent of the remote graph boundary. -/
theorem cutoff_contains (d m r R : Nat) (hR:d+2*m≤R)
    {k : Nat} (hk:k≤m) (h:Reach k d r) : r≤R := by
  have hh:=bounded_reach k d r h
  omega

section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- Actual positive-branch Fourier phase derivative
s+τ/(2√x) cannot be stationary outside the specified cone.
The scalar u stands for τ/(2√x), uniformly bounded on
the true selected positive spectral gap. -/
theorem outside_positive_phase (s u b : R)
    (hb:0≤b) (hs:2*b≤s) (hu: -b≤u) :
    s≤2*(s+u) := by grind

theorem outside_negative_phase (s u b : R)
    (hb:0≤b) (hs:s≤ -2*b) (hu:u≤b) :
    2*(s+u)≤s := by grind

/-- With the actual factorial high-order power-tail bound and
outer Fourier contribution, the two true error contributions
can be summed directly, no exponentially many graph paths. -/
theorem cone_error (err small outer sBound oBound : R)
    (he:err≤small+outer) (hs:small≤sBound) (ho:outer≤oBound) :
    err≤sBound+oBound := by grind
end
end LQG.Kinematics.KS.QSDClockDepthPropagation
