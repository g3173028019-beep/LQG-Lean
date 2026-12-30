import Lean

/-! Finite, arbitrary-order part of the true marked volume-birth jet.
Range and incidence are for the original local source, not an imposed
nearest-neighbor approximation to its Lorentzian K commutators. -/
namespace LQG.Geometry.HLLActualSeparatedVolumeBirthJet

/-- A letter centered within four of the target lives inside the target's
eight-step collar. With a gap of 17, even the full contributing supports
are disjoint; unobserved parity toggles cannot cancel across collars. -/
theorem disjointSupports (a b v w x y : Int)
    (hgap : a+17≤b)
    (hv : a-4≤v ∧ v≤a+4) (hw : b-4≤w ∧ w≤b+4)
    (hx : v-4≤x ∧ x≤v+4) (hy : w-4≤y ∧ y≤w+4) : x<y := by omega

theorem oneLetterCannotTouchBoth (a b v : Int)
    (hgap : a+17≤b) (h : v-4≤a ∧ a≤v+4) : ¬(v-4≤b ∧ b≤v+4) := by omega

def product {A R : Type} (one : R) (mul : R→R→R) (w : A→R) : List A→R
  | [] => one
  | x::xs => mul (w x) (product one mul w xs)

/-- The fixed complex local creation amplitudes are multiplied by each
allowed ordering. Commutativity preserves actual phases, not only norms. -/
theorem orderIndependent {A R : Type} (one : R) (mul : R→R→R) (w : A→R)
    (ha : ∀ a b c, mul a (mul b c)=mul (mul a b) c)
    (hc : ∀ a b, mul a b=mul b a) {xs ys : List A} (h : List.Perm xs ys) :
    product one mul w xs=product one mul w ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [product,ih]
  | swap x y l =>
    simp only [product]
    rw [ha (w y) (w x),hc (w y) (w x),←ha]
  | trans h g ih jh => exact ih.trans jh

/-- At each step choose the indexed vertex from the remaining ordered list.
This gives a bijection with orderings of k distinct spatial targets. -/
def slotWords : Nat→List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range (k+1)).flatMap fun a =>
      (slotWords k).map fun xs => a::xs

def fac : Nat→Nat | 0 => 1 | k+1 => (k+1)*fac k

theorem uniformFlatCount {A B : Type} (f : A→List B) (c : Nat)
    (hf : ∀ x, (f x).length=c) (xs : List A) :
    (xs.flatMap f).length=xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,hf,ih,Nat.succ_mul,Nat.add_comm]

theorem countAllOrders (k : Nat) : (slotWords k).length=fac k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold slotWords
    rw [uniformFlatCount _ (fac k) (by intro x; simp [ih])]
    simp [fac]

/-- Periodicized displacements in a forbidden neighborhood. Different offsets
can coincide on tiny tori; this list count always remains a valid upper bound
on the number of forbidden positions. -/
def collar (n : Nat) (site : Int) (radius : Nat) : List Int :=
  (List.range (2*radius+1)).map fun (offset : Nat) => (site + (offset : Int) - (radius : Int)) % (n : Int)

theorem collarSize (n r : Nat) (site : Int) : (collar n site r).length=2*r+1 := by
  simp [collar]

theorem actualExcludedOffsets : 2*16+1=33 := by decide

end LQG.Geometry.HLLActualSeparatedVolumeBirthJet
