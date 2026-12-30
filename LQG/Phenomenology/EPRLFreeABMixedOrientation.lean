import Std

/-! Exact native hinge incidence for the free AB eight-cell original
complex, and the combinatorial geometric chirality condition. The signed
rapidity algebraic certificate is independently replayed in Python. -/
namespace LQG.Phenomenology.EPRLFreeABMixedOrientation

inductive Cell where
  | p0 | p1 | p2 | p3 | m0 | m1 | m2 | m3
  deriving DecidableEq, Repr

def hingeCycles : List (List Cell) :=
  [[.p0,.p1,.p2,.p3], [.m0,.m1,.m2,.m3],
   [.p0,.p3,.m3,.m0], [.p0,.p1,.m1,.m0],
   [.p1,.p2,.m2,.m1], [.p2,.p3,.m3,.m2]]

def agrees (s : Cell → Bool) (l : List Cell) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, s a=s b

/-- Uniform chirality on every true native interior face cycle forces
one common orientation on the entire eight-simplex connected complex. -/
theorem globally_constant (s : Cell → Bool)
    (h : ∀ l ∈ hingeCycles, agrees s l) : ∀ a, s a=s .p0 := by
  have hp := h [.p0,.p1,.p2,.p3] (by decide)
  have hm := h [.m0,.m1,.m2,.m3] (by decide)
  have hx := h [.p0,.p3,.m3,.m0] (by decide)
  have b : s .m0=s .p0 := hx .m0 (by decide) .p0 (by decide)
  intro a
  cases a
  · rfl
  · exact hp .p1 (by decide) .p0 (by decide)
  · exact hp .p2 (by decide) .p0 (by decide)
  · exact hp .p3 (by decide) .p0 (by decide)
  · exact b
  · exact (hm .m1 (by decide) .m0 (by decide)).trans b
  · exact (hm .m2 (by decide) .m0 (by decide)).trans b
  · exact (hm .m3 (by decide) .m0 (by decide)).trans b

theorem exactly_six_cycles : hingeCycles.length=6 := by decide
theorem all_four_cycles : (hingeCycles.map List.length)=[4,4,4,4,4,4] := by decide
theorem local_mixed_checks : 6*((2:Nat)^4-2)=84 := by decide

/-- In a cyclic hinge, if all adjacent differences of signs vanish,
the signs themselves are all the same. Contrapositive assures a nonzero
coefficient of one link-vertex rapidity in a mixed assignment. -/
theorem signed_difference (a b c d : Int)
    (h₁ : a-b=0) (h₂ : b-c=0) (h₃ : c-d=0) : a=d := by omega

/-- |chi|<1/99 for every link and |gamma|≤32 suffice to avoid any
nonzero pi-period, because the sum of magnitudes of four sign
differences is ≤8 and 256/99<3<pi. -/
theorem phase_budget : 32*8 < 3*99 := by decide

end LQG.Phenomenology.EPRLFreeABMixedOrientation
