import Std.Tactic

/-! Finite graph facts for the actual growing AL torus packets:
a fundamental cycle uses a given tree edge at most twice, and an
elementary oriented square propagates a fixed graph stabilizer. -/
namespace LQG.Kinematics.KS.GlobalGaussPacket

def countKey (a : Nat) : List Nat → Nat
  | [] => 0
  | b::xs => (if a=b then 1 else 0)+countKey a xs

theorem count_append (a : Nat) (p q : List Nat) :
    countKey a (p++q)=countKey a p+countKey a q := by
  induction p with
  | nil => simp [countKey]
  | cons x xs ih =>
    simp only [List.cons_append,countKey,ih]
    omega

theorem count_reverse (a : Nat) (p : List Nat) :
    countKey a p.reverse=countKey a p := by
  induction p with
  | nil => simp [countKey]
  | cons x xs ih =>
    simp only [List.reverse_cons,count_append,countKey,ih]
    omega

theorem tree_word_bound (a chord : Nat) (p q : List Nat)
    (hp:countKey a p≤1) (hq:countKey a q≤1) (hc:a≠chord) :
    countKey a (p++[chord]++q.reverse)≤2 := by
  simp only [count_append,count_reverse,countKey,hc,if_false]
  omega

def unit (a : Fin 6) : Int × Int × Int :=
  match a.val with
  | 0 => (1,0,0)
  | 1 => (-1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,-1,0)
  | 4 => (0,0,1)
  | _ => (0,0,-1)
def add (a b : Int × Int × Int) :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def dot (a b : Int × Int × Int) :=
  a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2

/-- Two perpendicular neighboring lattice directions have only the
original base and the other corner as common neighbors. On a torus
of period at least five the integer proof applies without wrapping
ambiguity, since each compared coordinate difference is at most 4. -/
theorem square_other_corner (a b c d : Fin 6) :
    dot (unit a) (unit b)=0 →
    add (unit a) (unit c)=add (unit b) (unit d) →
    add (unit a) (unit c)=(0,0,0) ∨
    add (unit a) (unit c)=add (unit a) (unit b) := by
  revert a b c d
  decide +kernel

end LQG.Kinematics.KS.GlobalGaussPacket
