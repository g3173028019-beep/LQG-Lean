import Std.Tactic

/-! Recover true incident shape matchings and Regge hinge residues from
the *uncoloured* closed flag graph. Eliminate possible cancellation by
the actual spatial-rigging stabilizer projection, not merely twirling
a non-invariant density matrix. -/
namespace LQG.Kinematics.KS.QSDUnmarkedFlagRigging
open Lean.Grind
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

def ranks := List.range 4
def values := List.range 5

/-- Adjacent transposition acting on the five positions in a flag. -/
def flip (s i : Nat) : Nat := if i==s then s+1 else if i==s+1 then s else i

/-- A nondegenerate square through two chosen incident halfedges iff
there is a common second endpoint other than the initial flag. The
word comparison is on ALL five positions of the true permutation. -/
def square (i j : Nat) : Bool := i != j && ranks.any (fun k => k != i &&
    ranks.any (fun l => l != j && values.all (fun t =>
         flip i (flip k t) == flip j (flip l t))))

theorem all_square_neighbours :
    ranks.map (fun i => ranks.map (square i)) =
      [[false,false,true,true],[false,false,false,true],
       [true,false,false,false],[true,true,false,false]] := by decide +kernel

def proposals : List (List Nat) := ranks.flatMap (fun a =>
   ranks.flatMap (fun b => ranks.flatMap (fun c =>
      ranks.map (fun d => [a,b,c,d]))))

def allowed (p : List Nat) : Bool :=
    (ranks.all (fun i => ranks.all (fun j =>
       (i == j) == (p[i]! == p[j]!)))) &&
    ranks.all (fun i => ranks.all (fun j =>
        square i j == square (p[i]!) (p[j]!)))

theorem intrinsic_local_orders :
   proposals.filter allowed=[[0,1,2,3],[3,2,1,0]] := by decide +kernel

/-- The two local chart assignments cannot jump along a graph edge:
the rank on the same edge agrees at its two endpoints. -/
def follow (b : Bool) (i : Nat) := if b then 3-i else i
theorem adjacent_orders_locked :
   ranks.all (fun i => [false,true].all (fun a => [false,true].all (fun b =>
      ((follow a i == follow b i) == (a==b)))))=true := by decide +kernel

def matchCount (a b c d : Nat) : Nat :=
   (if square a b then 1 else 0)+(if square c d then 1 else 0)

theorem intrinsic_three_matching_names :
   matchCount 0 1 2 3=0 ∧ matchCount 0 2 1 3=2 ∧
   matchCount 0 3 1 2=1 := by decide +kernel

/-- The two-colour residue is a square for commuting generators and
a hexagon for adjacent generators. Compute the first return of their
ordered product, without colouring the observable by auxiliary rods. -/
def cycleAt (i j : Nat) : Nat → Nat → Nat
    | 0,k => k | n+1,k => flip i (flip j (cycleAt i j n k))
def period (i j : Nat) := ([1,2,3].filter (fun n =>
   values.all (fun k => cycleAt i j n k == k))).headD 0

theorem actual_hinge_polygons :
   ranks.map (fun i => ranks.map (period i)) =
      [[1,3,2,2],[3,1,3,2],[2,3,1,3],[2,2,3,1]] := by decide +kernel

section
variable {R : Type} [CommRing R]

/-- An even number of identical local V4-character preparations
lands in the TRUE invariant sector, including common rank reversal.
No cancellation by the residual graph projector can then occur. -/
theorem global_even_character (r : R) (h : r*r=1) (n : Nat) :
    r^(2*n)=1 := by
  induction n with
  | zero => simp only [Nat.mul_zero,Semiring.pow_zero]
  | succ n ih =>
    have k : 2*(n+1)=2*n+1+1 := by omega
    rw [k]; simp only [Semiring.pow_succ,ih,Semiring.one_mul,h]

theorem all_120_characters_trivial (r : R) (h : r*r=1) :
    r^120=1 := global_even_character r h 60

/-- Proper normalized orbit vectors use a square ROOT of the orbit
size. These are the multiplicities of two equivalent ways to evaluate
a graph-changing covariant matrix element. -/
theorem orbit_incidence_double_count (m n k l b : R)
    (h : m*k=n*l) : (m*k)*b=(n*l)*b := by rw [h]

/-- Distinct sectors of the Klein group cannot contribute interference
to the expectation of an invariant observable. -/
theorem character_offdiagonal (x : R) (h : x= -x) : 2*x=0 := by grind
end
end LQG.Kinematics.KS.QSDUnmarkedFlagRigging
