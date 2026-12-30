import Lean

/-! Graph support induction for the actual local terms of the
original signed gravity+massless scalar source. The Lorentzian
double-K word is controlled by expanding its genuine commutators,
so a single interaction star lies in radius six. -/
namespace LQG.Geometry.HanLiuActualFullSourceDistanceLocality
open Lean.Grind

variable {V : Type}
variable (d : V → V → Nat)

def grow (r : Nat) (A : V → Prop) (v : V) : Prop :=
  ∃ u, A u ∧ d u v ≤ r

/-- Shared support of a radius-two Euclidean star and the
radius-one volume star forces the latter inside radius three
once their shared edge's endpoint is identified. -/
theorem KstarBound
    (tri : ∀ u v w, d u w ≤ d u v+d v w)
    (v w x : V) (hvw : d v w≤2) (hwx : d w x≤1) :
    d v x≤3 := by
  have h := tri v w x
  omega

/-- The subsequent holonomy-K commutator connects only stars
whose centers lie at most three apart. Two such K factors in
a Lorentzian term both lie within radius six of its center. -/
theorem lorentzianStarBound
    (tri : ∀ u v w, d u w ≤ d u v+d v w)
    (v u x : V) (hvu : d v u≤3) (hux : d u x≤3) :
    d v x≤6 := by
  have h := tri v u x
  omega

theorem oneWordDiameter
    (tri : ∀ u v w, d u w ≤ d u v+d v w)
    (v x y : V) (hx : d x v≤6) (hy : d v y≤6) :
    d x y≤12 := by
  have h := tri x v y
  omega

/-- An interaction word overlapping a current active support
enlarges that support by no more than its true diameter. -/
theorem growCompose
    (tri : ∀ u v w, d u w ≤ d u v+d v w)
    (r s : Nat) (A : V → Prop) (v : V) :
    grow d s (grow d r A) v → grow d (r+s) A v := by
  rintro ⟨w, ⟨u, hu, huw⟩, hwv⟩
  refine ⟨u,hu,?_⟩
  have h := tri u w v
  omega

def steps (r : Nat) (A : V → Prop) : Nat → V → Prop
  | 0 => A
  | n+1 => grow d r (steps r A n)

/-- Actual nested commutator support is bounded by k
interaction-diameter growths. -/
theorem distanceInduction
    (diag : ∀ u, d u u=0)
    (tri : ∀ u v w, d u w ≤ d u v+d v w)
    (r : Nat) (A : V → Prop) (k : Nat) (v : V)
    (h : steps d r A k v) :
    grow d (r*k) A v := by
  induction k generalizing v with
  | zero =>
    exact ⟨v,h,by rw [diag]; omega⟩
  | succ k ih =>
    obtain ⟨u,hu,huv⟩ := h
    obtain ⟨w,hw,hwu⟩ := ih u hu
    refine ⟨w,hw,?_⟩
    have ht := tri w u v
    rw [Nat.mul_succ]
    omega

/-- If every real material vertex in the source and detector
supports is farther than the k-step radius, no k-th nested
word can overlap the detector. -/
theorem distantNoOverlap
    (diag : ∀ u, d u u=0)
    (tri : ∀ u v w, d u w ≤ d u v+d v w)
    (r k : Nat) (A B : V → Prop)
    (hfar : ∀ u v, A u → B v → r*k<d u v)
    (v : V) (hb : B v) :
    ¬steps d r A k v := by
  intro h
  obtain ⟨u,hu,huv⟩ := distanceInduction d diag tri r A k v h
  have hlt := hfar u v hu hb
  omega

end LQG.Geometry.HanLiuActualFullSourceDistanceLocality
