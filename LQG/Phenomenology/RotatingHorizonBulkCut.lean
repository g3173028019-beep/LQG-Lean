import Std

/-! # Actual intermediate Gauss representation of an ordered horizon
Enumerate all integrable SU(2)ₖ channels, not independently assigned
magnetic steps. The number of histories through a given cut glues by
their shared representation. A related *path* invariant is the minimum
Chern–Simons level required anywhere along the full ordinary SU(2)
history; this is not just its maximum intermediate spin. Brownian
bridge, Schmidt and CS-capacity limits: horizon-bulk-cut.md. -/
namespace LQG.Phenomenology.RotatingHorizonBulkCut

def triangle (u a v:Nat) : Prop := u≤a+v ∧ a≤u+v ∧ v≤u+a
instance (u a v:Nat) : Decidable (triangle u a v) := by
  unfold triangle; infer_instance

def ordinary (u a v:Nat) : Prop := triangle u a v ∧ (u+a+v)%2=0
instance (u a v:Nat) : Decidable (ordinary u a v) := by
  unfold ordinary; infer_instance

def level (u a v:Nat) := (u+a+v)/2

def step (k u a:Nat) : List Nat :=
  (List.range (k+1)).filter (fun v=>decide (ordinary u a v ∧ u+a+v≤2*k))

def cut (k:Nat) (h:Nat) : List Nat → List Nat
  | []=>[h]
  | a::xs=>(step k h a).flatMap (fun v=>cut k v xs)

/-- Multiplicities are retained at the cut, so repeating the same
representation after different physical paths contributes repeatedly. -/
theorem concatenate (k h:Nat) (xs ys:List Nat) :
    cut k h (xs++ys)=(cut k h xs).flatMap (fun v=>cut k v ys) := by
  induction xs generalizing h with
  | nil => simp [cut]
  | cons a xs ih => simp [cut,List.flatMap_assoc,ih]

def success (k c:Nat) (ys:List Nat) : List Nat → Nat
  | []=>0
  | h::hs=>(cut k h ys).count c + success k c ys hs

private theorem count_glue (k c:Nat) (ys hs:List Nat) :
    (hs.flatMap (fun h=>cut k h ys)).count c = success k c ys hs := by
  induction hs with
  | nil => simp [success]
  | cons h hs ih => simp [success,ih]

/-- Wordwise true count, valid for arbitrary lengths/colours, including
reducible sequences with zero multiplicity. -/
theorem cut_count (k h c:Nat) (xs ys:List Nat) :
    (cut k h (xs++ys)).count c = success k c ys (cut k h xs) := by
  rw [concatenate,count_glue]

theorem true_level (u a v k:Nat) (ok:ordinary u a v) :
    v∈step k u a ↔ level u a v≤k := by
  simp [step,ok,level]
  obtain ⟨tr,pa⟩:=ok
  unfold triangle at tr
  omega

theorem charge_level_gap (u a v:Nat) (ok:ordinary u a v) :
    max u v≤level u a v ∧ a≤level u a v ∧ 2*level u a v≤2*max u v+a := by
  obtain ⟨tr,pa⟩:=ok
  unfold triangle at tr; unfold level; omega

structure Link where
  before:Nat
  colour:Nat
  after:Nat

def needed : List Link→Nat
  | []=>0
  | x::xs=>max (level x.before x.colour x.after) (needed xs)

/-- The full path belongs to the finite-level theory precisely at and
above its path-dependent required level. -/
theorem admissible_at (xs:List Link) (k:Nat)
    (valid:∀ x∈xs, ordinary x.before x.colour x.after) :
    needed xs≤k ↔ ∀ x∈xs, x.after∈step k x.before x.colour := by
  induction xs with
  | nil => simp [needed]
  | cons x xs ih =>
    have hx:=true_level x.before x.colour x.after k (valid x (by simp))
    have tail:=ih (by intro y h; exact valid y (by simp [h]))
    simp [needed,Nat.max_le,hx,tail]
end LQG.Phenomenology.RotatingHorizonBulkCut
#print axioms LQG.Phenomenology.RotatingHorizonBulkCut.cut_count
#print axioms LQG.Phenomenology.RotatingHorizonBulkCut.charge_level_gap
#print axioms LQG.Phenomenology.RotatingHorizonBulkCut.admissible_at
