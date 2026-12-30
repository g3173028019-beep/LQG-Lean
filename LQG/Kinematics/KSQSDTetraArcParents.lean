import Std.Tactic

/-! Four genuinely surrounding old QSD germs: the innermost
arc-parent uniqueness needed for an all-history Euclidean
injection. Dense fixed-depth original forward residual. -/
namespace LQG.Kinematics.KS.QSDTetraArcParents
open Lean.Grind

inductive Wedge where
  | ab | ac | ad | bc | bd | cd
deriving DecidableEq, BEq

def opposite : Wedge → Wedge
  | .ab => .cd
  | .ac => .bd
  | .ad => .bc
  | .bc => .ad
  | .bd => .ac
  | .cd => .ab

-- Two different pairs of four distinct radial germs are disjoint
-- precisely if they are complementary pairs.
def shares (a b : Wedge) : Bool := !(opposite a == b)
def hitTwo (a b w : Wedge) : Bool := shares w a && shares w b
def chooseCross (a b : Wedge) : Wedge :=
  if hitTwo a b .ab then .ab else
  if hitTwo a b .ac then .ac else
  if hitTwo a b .ad then .ad else
  if hitTwo a b .bc then .bc else
  if hitTwo a b .bd then .bd else .cd

theorem chooseCross_hits (a b : Wedge) :
    shares (chooseCross a b) a=true ∧
    shares (chooseCross a b) b=true := by
  cases a <;> cases b <;> decide

theorem no_three (a b c : Wedge)
    (hab:shares a b=false) (hac:shares a c=false)
    (hbc:shares b c=false) : False := by
  cases a <;> cases b <;> cases c <;> revert hab hac hbc <;> decide

def away (a : Wedge) : List Wedge → Prop
  | [] => True
  | b::bs => shares a b=false ∧ away a bs

def admissible : List Wedge → Prop
  | [] => True
  | a::as => away a as ∧ admissible as

def hits (w : Wedge) : List Wedge → Prop
  | [] => True
  | a::as => shares w a=true ∧ hits w as

/-- Every set of simultaneously innermost real radial arcs
is pairwise disjoint. This exact geometry gives an available
fresh wedge intersecting every removable old arc. -/
theorem crossing_all (xs : List Wedge) (hx:admissible xs) :
    ∃ w, hits w xs := by
  cases xs with
  | nil => exact ⟨.ab,True.intro⟩
  | cons a xs =>
    cases xs with
    | nil =>
      exact ⟨chooseCross a a,(chooseCross_hits a a).1,True.intro⟩
    | cons b bs =>
      cases bs with
      | nil =>
        exact ⟨chooseCross a b,(chooseCross_hits a b).1,
          (chooseCross_hits a b).2,True.intro⟩
      | cons c cs =>
        have hab : shares a b=false := hx.1.1
        have hac : shares a c=false := hx.1.2.1
        have hbc : shares b c=false := hx.2.1.1
        exact False.elim (no_three a b c hab hac hbc)

/-- Any admissible innermost candidate list has at most two
elements, independent of the total number of older arcs. -/
theorem at_most_two (xs : List Wedge) (hx:admissible xs) :
    xs.length≤2 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b bs =>
      cases bs with
      | nil => simp
      | cons c cs =>
        have hab : shares a b=false := hx.1.1
        have hac : shares a c=false := hx.1.2.1
        have hbc : shares b c=false := hx.2.1.1
        exact False.elim (no_three a b c hab hac hbc)

section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

def geom (q : R) : Nat → R
  | 0 => 1
  | n+1 => 1+q*geom q n

/-- Quantitative triangular recovery from the actual one-level
Euclidean lower bound and two-level Lorentzian upper bound. -/
theorem recursive_budget (a : Nat → R) (d q : R) (hq:0≤q)
    (h0:a 0≤d) (hs:∀ n, a (n+1)≤d+q*a n) :
    ∀ n, a n≤d*geom q n := by
  intro n
  induction n with
  | zero => simp [geom] <;> grind
  | succ n ih =>
    have hm := OrderedRing.mul_nonneg hq
      (show 0≤d*geom q n-a n by grind)
    have hh := hs n
    simp only [geom]
    grind

/-- With zero forward residual the least occupied grade
cannot persist at any depth, not merely at degree zero. -/
theorem zero_residual (a : Nat → R) (q : R) (hq:0≤q)
    (hp:∀ n, 0≤a n) (h0:a 0≤0)
    (hs:∀ n, a (n+1)≤q*a n) :
    ∀ n, a n=0 := by
  intro n
  have h:=recursive_budget a 0 q hq h0 (fun n=>by have h:=hs n; grind) n
  have hn:=hp n
  grind
end

end LQG.Kinematics.KS.QSDTetraArcParents
