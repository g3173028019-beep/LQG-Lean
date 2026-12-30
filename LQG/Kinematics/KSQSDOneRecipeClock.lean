import LQG.Kinematics.KSQSDUnmeasuredParityClock

/-! Exact finite parts of the common autonomous-clock recipe.  A
nonzero finite sum of exponentials with distinct slopes cannot have a
vanishing jet through its number of rivals.  The material scaling and the
positive feedback difference are checked separately from that test. -/

namespace LQG.Kinematics.KSQSDOneRecipeClock
open Lean.Grind

section DistinctSlopes
variable {F : Type} [Field F]

/-- Multiplier of successive differential annihilators (d/dτ - b). -/
def killP (x : F) : List F → F
  | [] => 1
  | b::bs => (x-b)*killP x bs

/-- The n-th derivative at zero of the finite exponential sum, after
applying the listed differential annihilators. Pair = (slope, weight). -/
def jet (n : Nat) (kills : List F) : List (F×F) → F
  | [] => 0
  | (x,c)::xs => c*x^n*killP x kills + jet n kills xs

theorem jet_step (n : Nat) (b : F) (ks : List F) (xs : List (F×F)) :
    jet n (b::ks) xs = jet (n+1) ks xs-b*jet n ks xs := by
  induction xs with
  | nil => simp [jet]; grind
  | cons p xs ih =>
    obtain ⟨x,c⟩ := p
    simp only [jet, killP, Semiring.pow_succ]
    grind

theorem killed (x : F) (ks : List F) (h : x∈ks) : killP x ks=0 := by
  induction ks with
  | nil => simp at h
  | cons b ks ih =>
    rcases List.mem_cons.mp h with h | h
    · subst b; simp [killP]; grind
    · have hh := ih h
      simp [killP,hh]; grind

theorem survives (x : F) (ks : List F) (h : x∉ks) : killP x ks≠0 := by
  induction ks with
  | nil => simp [killP]; grind
  | cons b ks ih =>
    have hne : x ≠ b := fun hb => h (by simp [hb])
    have hh := ih (fun hk => h (List.mem_cons_of_mem b hk))
    simp only [killP]; grind

theorem all_killed (n : Nat) (ks : List F) (xs : List (F×F))
    (h : ∀ p∈xs, p.1∈ks) : jet n ks xs=0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,c⟩ := p
    have hk := killed x ks (h (x,c) (by simp))
    have hr := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp [jet,hk,hr]; grind

theorem vanishing_derivatives (ks : List F) (n : Nat) (xs : List (F×F))
    (h : ∀ i, i≤n+ks.length → jet i [] xs=0) : jet n ks xs=0 := by
  induction ks generalizing n with
  | nil => exact h n (by simp)
  | cons b ks ih =>
    have h0 := ih n (fun i hi => h i (by simp only [List.length_cons]; omega))
    have h1 := ih (n+1) (fun i hi => h i (by simp only [List.length_cons]; omega))
    rw [jet_step,h0,h1]; grind

/-- The distinct rival terms need not themselves have distinct slopes.
A single isolated nonzero coefficient certifies one nonzero derivative. -/
theorem isolated_jet (x c : F) (xs : List (F×F)) (hc : c ≠ 0)
    (hx : x∉xs.map Prod.fst) :
    ∃ n, n≤xs.length ∧ jet n [] ((x,c)::xs)≠0 := by
  apply Classical.byContradiction
  intro hn
  have hall (k : Nat) (hk : k≤xs.length) : jet k [] ((x,c)::xs)=0 := by
    apply Classical.byContradiction
    intro hz
    exact hn ⟨k,hk,hz⟩
  have h0 := vanishing_derivatives (xs.map Prod.fst) 0 ((x,c)::xs)
      (fun i hi => hall i (by simpa using hi))
  have hkill := all_killed 0 (xs.map Prod.fst) xs
    (fun p hp => List.mem_map_of_mem hp)
  have hkeep := survives x (xs.map Prod.fst) hx
  simp [jet, hkill] at h0
  grind
end DistinctSlopes

/-- η=r², local h=r H, v=r³ V; common dimensionless time is t/r.
No control or measured geometry is rescaled separately. -/
theorem proper_scaling (r e a h v : Rat) (hr : r≠0) (ha : a≠0) :
    r*(r*h+(r*e/(r*r*r*a))*(r*r*r*v))/(r*r)=h+(e/a)*v := by
  grind

/-- Exact feedback difference after clearing the strictly positive
denominators. This is used for the cutoff-independent Lipschitz bound. -/
theorem feedback_difference (k a b : Rat) :
    k*b*b-k*a*a=k*(b-a)*(b+a) := by grind

#print axioms isolated_jet
#print axioms proper_scaling
end LQG.Kinematics.KSQSDOneRecipeClock
