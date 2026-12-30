import LQG.Kinematics.KSQSDUnmeasuredParityClock

/-! Prefix/spacing mechanism for unmeasured regular-scale geometry.
The recurrence and the original spin/clock hypotheses are established
analytically in the matching research note, not axiomatized as concluded
physics theorems here. -/
namespace LQG.Kinematics.KSQSDCleanPrefixRegularScale
open Lean.Grind

/-- Up to cyclic relabeling the next two permanent mixed arcs touch
0,3 and 1,3. An existing two-ray arc cannot avoid both. -/
theorem hits_protected {a b : Fin 4} (h : a ≠ b) :
    a=0 ∨ a=1 ∨ a=3 ∨ b=0 ∨ b=1 ∨ b=3 := by
  by_cases ha : a=2
  · rcases b with ⟨b,hb⟩
    omega
  · rcases a with ⟨a,ha'⟩
    omega

/-- Before the first double-survivor birth a word has added no more
surviving arcs than elapsed actions. -/
theorem no_earlier_double (p : List Nat) (h : ∀ x∈p, x≤1) :
    p.sum ≤ p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have ha := h a (by simp)
    have hp := ih (by intro x hx; exact h x (List.mem_cons_of_mem a hx))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem all_singles (p : List Nat) (h : ∀ x∈p, x≤1)
    (hs : p.sum=p.length) : ∀ x∈p, x=1 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have ha := h a (by simp)
    have hP : ∀ x∈p, x≤1 := by intro x hx; exact h x (List.mem_cons_of_mem a hx)
    have hsum := no_earlier_double p hP
    simp only [List.sum_cons, List.length_cons] at hs
    have he : a=1 := by omega
    have ht : p.sum=p.length := by omega
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · omega
    · exact ih hP ht x hx

/-- Any successful clean-prefix entry before the first double forces
the true prefix length to equal logical time; the next, one-prefix
too advanced, cannot survive the actual spectral interlacing. -/
theorem spectral_refusal (top second : Nat → Rat) (k n : Nat)
    (earliest : k≤n) (strict : ∀ a b, a<b → top a < top b)
    (below : ∀ m, second (m+1)<top m)
    (before : top n≤top k)
    (after : top (n+1)=top (k+2) ∨ top (n+1)≤second (k+2)) : False := by
  have hk : k=n := by
    by_cases h : k<n
    · have := strict k n h
      grind
    · omega
  subst n
  have up := strict (k+1) (k+2) (by omega)
  have down := below (k+1)
  grind

/-- The peak is multiplied by L=D+1. Adjacent profiles differ by
O(1/j), not merely O(1/D), after exact endpoint factorization. -/
theorem peak_increment (L p q : Rat) :
    (L+1)*q - L*p = p+(L+1)*(q-p) := by grind

/-- Signed top grows by about νj², one half of the neighboring
top-two gap 2νj². Strict inequalities are stable with room. -/
theorem spacing_margin (a b c ν : Rat) (hν : 0<ν)
    (hl : ν/2 < b-a) (hu : b-a < 3*ν/2) (hg : 3*ν/2 < b-c) :
    c<a ∧ a<b := by grind

/-- In the balanced endpoint, s,s,s are the three small areas and b
the remaining face. The small-pair and small-large correlations follow
from closure, and their determinant is strictly three-dimensional. -/
theorem three_face_gram (s b : Rat) :
    let d := (b*b-3*s*s)/6
    (s*s+2*d)*(s*s-d)*(s*s-d) =
      b*b*(9*s*s-b*b)*(9*s*s-b*b)/108 := by grind

theorem mixed_gram (s b d x : Rat)
    (hc : 3*x = -(b*b)) (hs : 6*d=b*b-3*s*s) :
    x= -(b*b)/3 ∧ d=(b*b-3*s*s)/6 := by grind

#print axioms hits_protected
#print axioms all_singles
#print axioms spectral_refusal
#print axioms three_face_gram
end LQG.Kinematics.KSQSDCleanPrefixRegularScale
