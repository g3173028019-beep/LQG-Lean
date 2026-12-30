import Std

/-! The exact finite chronological Dyson/Volterra transfer behind the
trapped KSW spherical scalar. Canonical sign-conjugated off-diagonal
rates are nonnegative. Delays are integer grid coordinates, while
weights are exact rationals. This formalizes the causal support,
positivity, direct atom, and total mass recursion, not continuum
Fourier analysis or convergence of the infinite measures. -/
namespace LQG.Phenomenology.KSWFiniteDelayTransfer
open Std Lean.Grind

structure Term where
  delay : Int
  weight : Rat
  deriving DecidableEq, Repr

def shifted (d : Int) (w : Rat) (xs : List Term) : List Term :=
  xs.map (fun t => ⟨t.delay+d, w*t.weight⟩)

def support (lo : Int) (xs : List Term) : Prop :=
  ∀ t ∈ xs, lo ≤ t.delay

def positive (xs : List Term) : Prop :=
  ∀ t ∈ xs, 0 ≤ t.weight

def advance (s : Int) (w : Rat) (A B : List Term) :
    List Term × List Term :=
  (A ++ shifted (2*s) w B, B ++ shifted (-2*s) w A)

def atom : Term := ⟨0,1⟩

theorem shifted_support (d lo : Int) (w : Rat) (xs : List Term)
    (h : support lo xs) : support (lo+d) (shifted d w xs) := by
  intro t ht
  unfold shifted at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have hp := h u hu
  change lo+d ≤ u.delay+d
  omega

theorem shifted_positive (d : Int) (w : Rat) (xs : List Term)
    (hw : 0 ≤ w) (h : positive xs) :
    positive (shifted d w xs) := by
  intro t ht
  unfold shifted at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact OrderedRing.mul_nonneg hw (h u hu)

theorem chronological_step (prev s : Int) (w : Rat) (A B : List Term)
    (hs : prev ≤ s) (hA : support 0 A)
    (hB : support (-2*prev) B) :
    support 0 (advance s w A B).1 ∧
    support (-2*s) (advance s w A B).2 := by
  constructor
  · intro t ht
    change t ∈ A ++ shifted (2*s) w B at ht
    rcases List.mem_append.mp ht with ha | hb
    · exact hA t ha
    · have hp := shifted_support (2*s) (-2*prev) w B hB t hb
      omega
  · intro t ht
    change t ∈ B ++ shifted (-2*s) w A at ht
    rcases List.mem_append.mp ht with hb | ha
    · have hp := hB t hb
      omega
    · have hp := shifted_support (-2*s) 0 w A hA t ha
      omega

theorem positive_step (s : Int) (w : Rat) (A B : List Term)
    (hw : 0 ≤ w) (hA : positive A) (hB : positive B) :
    positive (advance s w A B).1 ∧ positive (advance s w A B).2 := by
  constructor
  · intro t ht
    change t ∈ A ++ shifted (2*s) w B at ht
    rcases List.mem_append.mp ht with ha | hb
    · exact hA t ha
    · exact shifted_positive (2*s) w B hw hB t hb
  · intro t ht
    change t ∈ B ++ shifted (-2*s) w A at ht
    rcases List.mem_append.mp ht with hb | ha
    · exact hB t hb
    · exact shifted_positive (-2*s) w A hw hA t ha

theorem direct_atom_step (s : Int) (w : Rat) (A B : List Term)
    (h : atom ∈ A) : atom ∈ (advance s w A B).1 := by
  change atom ∈ A ++ shifted (2*s) w B
  exact List.mem_append.mpr (Or.inl h)

def total : List Term → Rat
  | [] => 0
  | t :: ts => t.weight + total ts

theorem total_append (xs ys : List Term) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons u us ih =>
    simp only [List.cons_append, total, ih]
    grind

theorem total_shifted (d : Int) (w : Rat) (xs : List Term) :
    total (shifted d w xs) = w*total xs := by
  induction xs with
  | nil => simp [shifted, total]
  | cons u us ih =>
    change w*u.weight + total (shifted d w us) =
      w*(u.weight+total us)
    rw [ih]
    grind

theorem exact_mass_recursion (s : Int) (w : Rat) (A B : List Term) :
    total (advance s w A B).1=total A+w*total B ∧
    total (advance s w A B).2=total B+w*total A := by
  simp [advance, total_append, total_shifted]

theorem exact_sum_difference (s : Int) (w : Rat) (A B : List Term) :
    total (advance s w A B).1+total (advance s w A B).2=
      (1+w)*(total A+total B) ∧
    total (advance s w A B).1-total (advance s w A B).2=
      (1-w)*(total A-total B) := by
  obtain ⟨h₁,h₂⟩ := exact_mass_recursion s w A B
  rw [h₁,h₂]
  grind

def orderedFrom (prev : Int) : List (Int × Rat) → Prop
  | [] => True
  | (s,w)::rest => prev≤s ∧ 0≤w ∧ orderedFrom s rest

def transfer : List (Int × Rat) → List Term → List Term → List Term × List Term
  | [], A, B => (A,B)
  | (s,w)::rest, A, B =>
    let step := advance s w A B
    transfer rest step.1 step.2

theorem finite_causal_positive (steps : List (Int × Rat))
    (prev : Int) (A B : List Term)
    (horder : orderedFrom prev steps)
    (hA : support 0 A) (hB : support (-2*prev) B)
    (hpA : positive A) (hpB : positive B)
    (hatom : atom ∈ A) :
    support 0 (transfer steps A B).1 ∧
    positive (transfer steps A B).1 ∧
    positive (transfer steps A B).2 ∧
    atom ∈ (transfer steps A B).1 := by
  induction steps generalizing prev A B with
  | nil => exact ⟨hA,hpA,hpB,hatom⟩
  | cons pair rest ih =>
    obtain ⟨hs,hw,hr⟩ := horder
    obtain ⟨hsa,hsb⟩ := chronological_step prev pair.1 pair.2 A B hs hA hB
    obtain ⟨hpa,hpb⟩ := positive_step pair.1 pair.2 A B hw hpA hpB
    have hm := direct_atom_step pair.1 pair.2 A B hatom
    exact ih pair.1 (advance pair.1 pair.2 A B).1
      (advance pair.1 pair.2 A B).2 hr hsa hsb hpa hpb hm

theorem initial_actual_grid (steps : List (Int × Rat)) (prev : Int)
    (h : orderedFrom prev steps) :
    support 0 (transfer steps [atom] []).1 ∧
    positive (transfer steps [atom] []).1 ∧
    positive (transfer steps [atom] []).2 ∧
    atom ∈ (transfer steps [atom] []).1 := by
  have ha : support 0 [atom] := by
    intro t ht
    have hta : t=atom := by simpa using ht
    subst t
    exact Int.le_refl 0
  have hb : support (-2*prev) [] := by simp [support]
  have hc : positive [atom] := by
    intro t ht
    have hta : t=atom := by simpa using ht
    subst t
    decide
  have hd : positive [] := by simp [positive]
  exact finite_causal_positive steps prev [atom] [] h ha hb hc hd (by simp)

end LQG.Phenomenology.KSWFiniteDelayTransfer
#print axioms LQG.Phenomenology.KSWFiniteDelayTransfer.finite_causal_positive
#print axioms LQG.Phenomenology.KSWFiniteDelayTransfer.exact_sum_difference
