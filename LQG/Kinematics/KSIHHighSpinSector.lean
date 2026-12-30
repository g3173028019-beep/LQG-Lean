import Std.Tactic

/-! Actual SU(2)_k fusion paths for exactly type-I compact charged
horizon states, including highest-level simple-current collapse. -/
namespace LQG.Kinematics.KS.IHHighSpinSector

/-- Doubled spin labels a,b,c. Integer triangle, parity and level
conditions, symmetric in all three labels. All allowed multiplicities are one. -/
def Fuse (k a b c : Nat) : Prop :=
  a≤k ∧ b≤k ∧ c≤k ∧ a≤b+c ∧ b≤a+c ∧ c≤a+b ∧
    a+b+c≤2*k ∧ (a+b+c)%2=0

theorem top_step (k a c : Nat) (ha : a≤k) :
    Fuse k a k c ↔ c=k-a := by
  unfold Fuse
  omega

theorem pair_channel (k n u : Nat) (hn : n≤k) :
    Fuse k n n (2*u) ↔ u≤min n (k-n) := by
  unfold Fuse
  omega

/-- Allowed cumulative labels after repeatedly inserting the same
doubled spin n, finishing in the vacuum. -/
def Walk (k n : Nat) : Nat → List Nat → Prop
  | a, [] => a=0
  | a, b::bs => Fuse k a n b ∧ Walk k n b bs

def Small (m : Nat) : List Nat → Prop
  | [] => True
  | u::xs => u≤m ∧ Small m xs

/-- For each quartet use intermediate doubled spin 2u and then
return to vacuum. Entries of the list need not be equal. -/
def encode (n : Nat) : List Nat → List Nat
  | [] => []
  | u::xs => n :: (2*u) :: n :: 0 :: encode n xs

theorem all_quartets (k n : Nat) (hn : n≤k) (xs : List Nat)
    (h : Small (min n (k-n)) xs) :
    Walk k n 0 (encode n xs) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    have hs : u≤min n (k-n) ∧ Small (min n (k-n)) xs := h
    have h1 : Fuse k 0 n n := by unfold Fuse; omega
    have h2 : Fuse k n n (2*u) := (pair_channel k n u hn).2 hs.1
    have h3 : Fuse k (2*u) n n := by unfold Fuse at h2 ⊢; omega
    have h4 : Fuse k n n 0 := by unfold Fuse; omega
    exact ⟨h1,h2,h3,h4,ih hs.2⟩

theorem encode_injective (n : Nat) (xs ys : List Nat)
    (h : encode n xs=encode n ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [encode]
  | cons a xs ih =>
    cases ys with
    | nil => simp [encode] at h
    | cons b ys =>
      have z : 2*a=2*b ∧ encode n xs=encode n ys := by
        simpa [encode] using h
      have w : a=b := by omega
      rw [w, ih ys z.2]

end LQG.Kinematics.KS.IHHighSpinSector
