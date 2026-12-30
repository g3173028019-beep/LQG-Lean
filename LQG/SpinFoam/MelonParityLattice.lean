import Std

/-! Exact binary selection lattice of the genuine four-shared-tetrahedron
self-energy foam, independent of any bound on its Lorentzian integrations.

The six internal doubled spins have parities 01,02,03,12,13,23;
there is one exterior parity a0,a1,a2,a3 at each of the four
vertices of this internal K4. The central SU(2) sign at a node imposes
the sum of its four incident doubled spins to be even. The allowed
parities are an affine three-bit lattice whenever the exterior parity
sum vanishes, and the lattice is empty otherwise. No assumption that
this parity condition is sufficient for a nonzero physical amplitude. -/
namespace LQG.SpinFoam.BulkParity

structure ExteriorBits where
  a0 : Bool
  a1 : Bool
  a2 : Bool
  a3 : Bool
  deriving DecidableEq, Repr

structure InternalBits where
  n01 : Bool
  n02 : Bool
  n03 : Bool
  n12 : Bool
  n13 : Bool
  n23 : Bool
  deriving DecidableEq, Repr

structure FreeBits where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq, Repr

def total (a : ExteriorBits) : Bool := ((a.a0 ^^ a.a1) ^^ a.a2) ^^ a.a3

def admissible (a : ExteriorBits) (n : InternalBits) : Prop :=
  ((n.n01 ^^ n.n02) ^^ n.n03) = a.a0 ∧
  ((n.n01 ^^ n.n12) ^^ n.n13) = a.a1 ∧
  ((n.n02 ^^ n.n12) ^^ n.n23) = a.a2 ∧
  ((n.n03 ^^ n.n13) ^^ n.n23) = a.a3

instance (a : ExteriorBits) (n : InternalBits) : Decidable (admissible a n) := by
  unfold admissible
  infer_instance

def reconstruct (a : ExteriorBits) (s : FreeBits) : InternalBits :=
  ⟨s.x,s.y,(s.x ^^ s.y) ^^ a.a0,s.z,(s.x ^^ s.z) ^^ a.a1,(s.y ^^ s.z) ^^ a.a2⟩

def restrict (n : InternalBits) : FreeBits := ⟨n.n01,n.n02,n.n12⟩

theorem xor_solve (x y z : Bool) : (x ^^ y) = z ↔ y = (x ^^ z) := by
  cases x <;> cases y <;> cases z <;> decide

theorem xor_cancel_end (x y z : Bool) : ((x ^^ y) ^^ ((x ^^ y) ^^ z)) = z := by
  cases x <;> cases y <;> cases z <;> decide

theorem exterior_constraint (a : ExteriorBits) :
    total a = false ↔ ((a.a0 ^^ a.a1) ^^ a.a2) = a.a3 := by
  cases a with
  | mk a0 a1 a2 a3 =>
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide

theorem last_constraint (a0 a1 a2 x y z : Bool) :
    ((((x ^^ y) ^^ a0) ^^ ((x ^^ z) ^^ a1)) ^^ ((y ^^ z) ^^ a2)) =
      ((a0 ^^ a1) ^^ a2) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases x <;> cases y <;> cases z <;> rfl

theorem reconstruct_admissible_iff (a : ExteriorBits) (s : FreeBits) :
    admissible a (reconstruct a s) ↔ total a = false := by
  unfold admissible reconstruct
  simp only [xor_cancel_end,last_constraint,true_and,←exterior_constraint a]

theorem restrict_reconstruct (a : ExteriorBits) (s : FreeBits) :
    restrict (reconstruct a s) = s := by
  cases s
  rfl

theorem reconstruct_restrict (a : ExteriorBits) (n : InternalBits)
    (hn : admissible a n) : reconstruct a (restrict n) = n := by
  cases n with
  | mk x y u z v w =>
    change ((x ^^ y) ^^ u) = a.a0 ∧ ((x ^^ z) ^^ v) = a.a1 ∧
      ((y ^^ z) ^^ w) = a.a2 ∧ ((u ^^ v) ^^ w) = a.a3 at hn
    obtain ⟨h0,h1,h2,_⟩ := hn
    have hu := (xor_solve (x ^^ y) u a.a0).mp h0
    have hv := (xor_solve (x ^^ z) v a.a1).mp h1
    have hw := (xor_solve (y ^^ z) w a.a2).mp h2
    change InternalBits.mk x y ((x ^^ y) ^^ a.a0) z ((x ^^ z) ^^ a.a1) ((y ^^ z) ^^ a.a2) =
      InternalBits.mk x y u z v w
    rw [←hu,←hv,←hw]

theorem affine_lattice (a : ExteriorBits) (n : InternalBits) :
    admissible a n ↔ total a = false ∧ ∃ s : FreeBits, reconstruct a s = n ∧ ∀ t : FreeBits, reconstruct a t = n → t = s := by
  constructor
  · intro hn
    have E := reconstruct_restrict a n hn
    have R : admissible a (reconstruct a (restrict n)) := by rw [E]; exact hn
    refine ⟨(reconstruct_admissible_iff a _).mp R,restrict n,E,?_⟩
    intro x hx
    rw [←hx,restrict_reconstruct]
  · intro ⟨ha,s,hs,_⟩
    exact hs ▸ (reconstruct_admissible_iff a s).mpr ha

def choices : List FreeBits :=
  [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,
   ⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]

def allowed (a : ExteriorBits) : List InternalBits :=
  if total a = false then choices.map (reconstruct a) else []

theorem all_free (s : FreeBits) : s ∈ choices := by
  cases s with
  | mk x y z => cases x <;> cases y <;> cases z <;> decide

theorem allowed_exact (a : ExteriorBits) (n : InternalBits) :
    n ∈ allowed a ↔ admissible a n := by
  by_cases ha : total a = false
  · rw [allowed,ite_eq_left ha,List.mem_map]
    constructor
    · rintro ⟨s,_,rfl⟩
      exact (reconstruct_admissible_iff a s).mpr ha
    · intro hn
      exact ⟨restrict n,all_free _,reconstruct_restrict a n hn⟩
  · rw [allowed,ite_eq_right ha]
    constructor
    · intro h; cases h
    · intro h; exact False.elim (ha ((affine_lattice a n).mp h).1)

theorem number_of_parity_classes (a : ExteriorBits) :
    (allowed a).length = if total a = false then 8 else 0 := by
  by_cases ha : total a = false <;> simp [allowed,ha,choices]

theorem parity_classes_distinct (a : ExteriorBits) : (allowed a).Nodup := by
  cases a with
  | mk a0 a1 a2 a3 =>
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide

#print axioms affine_lattice
#print axioms allowed_exact
#print axioms number_of_parity_classes
#print axioms parity_classes_distinct
end LQG.SpinFoam.BulkParity
