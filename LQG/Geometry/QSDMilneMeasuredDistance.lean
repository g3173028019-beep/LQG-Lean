import Lean
/-!
Finite metric extraction used after the scalar heat probes are read.
No measured row is presumed to obey the triangle inequality.
The analytic semigroup and mesh estimates are separate.
-/
namespace LQG.Geometry.QSDMilneMeasuredDistance

def mag (x : Rat) : Rat := if x < 0 then -x else x
def hi (x y : Rat) : Rat := if x < y then y else x

theorem magNonneg (a : Rat) : 0 ≤ mag a := by
  unfold mag; split <;> grind

theorem magSymm (a b : Rat) : mag (a-b)=mag (b-a) := by
  unfold mag; split <;> split <;> grind

theorem magBounds (x y : Rat) : mag x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  unfold mag; split <;> constructor <;> grind

theorem magTriangle (a b c : Rat) :
    mag (a-c) ≤ mag (a-b)+mag (b-c) := by
  unfold mag; repeat' first | split
  all_goals grind

theorem hiBounds (a b c : Rat) : hi a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  unfold hi; split <;> constructor <;> grind

theorem hiMembers (a b : Rat) : a ≤ hi a b ∧ b ≤ hi a b := by
  unfold hi; split <;> constructor <;> grind

/-- Coordinates need not be sample points. A row is an arbitrary
finite table, including a table built from heat-transfer measurements. -/
def row {X I : Type} (tab : X → I → Rat) (x y : X) : List I → Rat
  | [] => 0
  | k::ks => hi (mag (tab x k-tab y k)) (row tab x y ks)

theorem rowNonneg {X I : Type} (tab : X → I → Rat) (x y : X) (ks : List I) :
    0 ≤ row tab x y ks := by
  cases ks with
  | nil => change (0 : Rat) ≤ 0; decide
  | cons k ks =>
    have a := magNonneg (tab x k-tab y k)
    have b := (hiMembers (mag (tab x k-tab y k)) (row tab x y ks)).1
    exact Rat.le_trans a b

theorem rowRefl {X I : Type} (tab : X → I → Rat) (x : X) (ks : List I) :
    row tab x x ks=0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [row, ih, mag, hi]
    grind

theorem rowSymm {X I : Type} (tab : X → I → Rat) (x y : X) (ks : List I) :
    row tab x y ks=row tab y x ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [row, ih, magSymm (tab x k) (tab y k)]

theorem rowAt {X I : Type} (tab : X → I → Rat) (x y : X) {ks : List I} {k : I}
    (hk : k ∈ ks) : mag (tab x k-tab y k) ≤ row tab x y ks := by
  induction ks with
  | nil => simp at hk
  | cons l ls ih =>
    have ⟨hl,hr⟩:=hiMembers (mag (tab x l-tab y l)) (row tab x y ls)
    rcases List.mem_cons.mp hk with h|h
    · subst k; exact hl
    · exact Rat.le_trans (ih h) hr

theorem rowAll {X I : Type} (tab : X → I → Rat) (x y : X) (ks : List I) (q : Rat)
    (hq : 0 ≤ q) (hc : ∀ k ∈ ks, mag (tab x k-tab y k) ≤ q) :
    row tab x y ks ≤ q := by
  induction ks with
  | nil => exact hq
  | cons k ks ih =>
    apply (hiBounds _ _ _).2
    exact ⟨hc k (by simp), ih (fun j hj => hc j (by simp [hj]))⟩

theorem rowTriangle {X I : Type} (tab : X → I → Rat) (x y z : X) (ks : List I) :
    row tab x z ks ≤ row tab x y ks+row tab y z ks := by
  apply rowAll
  · have a:=rowNonneg tab x y ks; have b:=rowNonneg tab y z ks; grind
  · intro k hk
    have a:=rowAt tab x y hk
    have b:=rowAt tab y z hk
    have c:=magTriangle (tab x k) (tab y k) (tab z k)
    grind

/-- Uniform precision in each coordinate distorts *all* reconstructed
distances by at most twice that error, with no cardinality factor. -/
theorem rowUpperPerturb {X I : Type} (tab ref : X → I → Rat)
    (x y : X) (ks : List I) (eps : Rat) (he : 0 ≤ eps)
    (err : ∀ z k, mag (tab z k-ref z k) ≤ eps) :
    row tab x y ks ≤ row ref x y ks+2*eps := by
  apply rowAll
  · have a:=rowNonneg ref x y ks; grind
  · intro k hk
    have a:=(magBounds _ _).1 (err x k)
    have b:=(magBounds _ _).1 (err y k)
    have c:=(magBounds _ _).1 (rowAt ref x y hk)
    apply (magBounds _ _).2
    constructor <;> grind

/-- True distance rows embed isometrically if the finite anchor list
contains the point y. The error analysis does not assume the heat
table itself has zero diagonal or is already a metric. -/
theorem exactDistanceRows {X : Type} (d : X → X → Rat)
    (dn : ∀ x y, 0 ≤ d x y) (ds : ∀ x y, d x y=d y x)
    (dt : ∀ x y z, d x z ≤ d x y+d y z) (dz : ∀ x, d x x=0)
    (x y : X) (ks : List X) (hy : y ∈ ks) :
    row d x y ks=d x y := by
  have hu : row d x y ks ≤ d x y := by
    apply rowAll d x y ks (d x y) (dn x y)
    intro k _
    have a:=dt x y k; have b:=dt y x k; have c:=ds x y
    exact (magBounds _ _).2 ⟨by grind,by grind⟩
  have hl:=rowAt d x y hy
  have hd:=dn x y
  rw [dz y] at hl
  unfold mag at hl
  split at hl <;> grind

end LQG.Geometry.QSDMilneMeasuredDistance
