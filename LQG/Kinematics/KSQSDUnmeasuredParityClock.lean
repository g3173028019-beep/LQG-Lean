import LQG.Kinematics.KSQSDImmirziMoment
/-! Exact finite-history noninterference underlying the autonomous
clock-jet result. The listed integers are saturation-defect increments
already carried by the real radial labels of individual arcs. Permutations
allow independent rays to be reordered; they do not erase the labels. -/
namespace LQG.Kinematics.KSQSDUnmeasuredParityClock
open Lean.Grind

private theorem permSum {s t : List Int} (h : s.Perm t) : s.sum=t.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [List.sum_cons, ih]
  | swap x y s => simp [List.sum_cons]; omega
  | trans h k ih jk => exact ih.trans jk

def Nonneg (s : List Int) : Prop := ∀ x ∈ s, 0 ≤ x

private theorem permNonneg {s t : List Int} (h : s.Perm t) (hp : Nonneg s) :
    Nonneg t := fun x hx => hp x (h.mem_iff.mpr hx)

/-- Third index counts a true double-arc move; directions are not assumed. -/
inductive Step (s t : List Int) : Nat → Prop where
  | ePlus (a : Int) (lo : -1≤a) (hi : a≤1) (h : t.Perm (a::s)) : Step s t 0
  | tPlus (a b : Int) (la : -1≤a) (ha : a≤1) (lb : -1≤b) (hb : b≤1)
      (h : t.Perm (a::b::s)) : Step s t 1
  | eMinus (a : Int) (lo : -1≤a) (hi : a≤1) (h : s.Perm (a::t)) : Step s t 0
  | tMinus (a b : Int) (la : -1≤a) (ha : a≤1) (lb : -1≤b) (hb : b≤1)
      (h : s.Perm (a::b::t)) : Step s t 1

theorem step_bound {s t : List Int} {c : Nat} (h : Step s t c) :
    t.sum - s.sum ≤ 2 := by
  cases h with
  | ePlus a lo hi hh => have h' := permSum hh; simp [List.sum_cons] at h'; omega
  | tPlus a b la ha lb hb hh => have h' := permSum hh; simp [List.sum_cons] at h'; omega
  | eMinus a lo hi hh => have h' := permSum hh; simp [List.sum_cons] at h'; omega
  | tMinus a b la ha lb hb hh => have h' := permSum hh; simp [List.sum_cons] at h'; omega

theorem one_increment {s t : List Int} {c : Nat} (h : Step s t c)
    (hs : Nonneg s) (hinc : t.sum=s.sum+1) :
    Nonneg t ∧ t.length=s.length+1+c := by
  cases h with
  | ePlus a la ha hh =>
    have he := permSum hh
    simp [List.sum_cons] at he
    have hp : Nonneg (a :: s) := by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · omega
      · exact hs x h
    exact ⟨permNonneg hh.symm hp, by simpa using hh.length_eq⟩
  | tPlus a b la ha lb hb hh =>
    have he := permSum hh
    simp [List.sum_cons] at he
    have hp : Nonneg (a :: b :: s) := by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · omega
      · rcases List.mem_cons.mp h with h | h
        · omega
        · exact hs x h
    exact ⟨permNonneg hh.symm hp, by simpa using hh.length_eq⟩
  | eMinus a la ha hh =>
    have he := permSum hh
    simp [List.sum_cons] at he
    have hp := permNonneg hh hs a (by simp)
    omega
  | tMinus a b la ha lb hb hh =>
    have he := permSum hh
    simp [List.sum_cons] at he
    have hp := permNonneg hh hs a (by simp)
    have hp' := permNonneg hh hs b (by simp)
    omega

/-- Only the physical spectral parity is inserted in the algebraic
witness. No step, direction, or intermediate cubic eigenline is selected. -/
inductive Run : Nat → Nat → List Int → Prop where
  | bare : Run 0 0 []
  | next {n k c : Nat} {s t : List Int} (run : Run n k s) (step : Step s t c)
      (odd : (t.sum - s.sum)%2=1) : Run (n+1) (k+c) t

theorem saturation {n k : Nat} {s : List Int} (r : Run n k s) :
    s.sum ≤ (n:Int) ∧ (s.sum=(n:Int) → Nonneg s ∧ s.length=n+k) := by
  induction r with
  | bare => simp [Nonneg]
  | @next n k c s t run step odd ih =>
    have hstep := step_bound step
    obtain ⟨hle,h⟩ := ih
    constructor
    · omega
    · intro ht
      have hs : s.sum=(n:Int) := by omega
      obtain ⟨hp,hl⟩ := h hs
      have hi : t.sum = s.sum+1 := by omega
      obtain ⟨hp',hl'⟩ := one_increment step hp hi
      exact ⟨hp', by omega⟩

/-- An r-word landing at the true r-arc, defect-r readout after odd
increments contains NO Lorentzian factors. Saturation propagates from
the terminal record; the Run definition allowed both T and its adjoint. -/
theorem no_double {n k : Nat} {s : List Int} (r : Run n k s)
    (hD : s.sum=(n:Int)) (hG : s.length=n) : k=0 := by
  have h := ((saturation r).2 hD).2
  omega

/-- Distinct actual squared driver gaps test all polynomial relations
between the even jets; after division by positive gaps the same statement
tests the odd jets. -/
theorem jet_node_test {F : Type} [Field F] (gaps p : List F)
    (hg : gaps.Nodup) (hdeg : p.length≤gaps.length)
    (h : ∀ x ∈ gaps, KSQSDImmirziMoment.ev p x=0) :
    ∀ z, KSQSDImmirziMoment.ev p z=0 := by
  intro z
  apply Classical.byContradiction
  intro hz
  have := KSQSDImmirziMoment.roots_lt gaps p z hz hg h
  omega

#print axioms saturation
#print axioms no_double
#print axioms jet_node_test
end LQG.Kinematics.KSQSDUnmeasuredParityClock
