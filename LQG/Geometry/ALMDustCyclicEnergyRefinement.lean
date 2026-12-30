import Lean

/-! Dyadic finite-geometry counts, physical clock scaling and
conditional norm transport for the measured dust-energy refinement. -/
namespace LQG.Geometry.ALMDustCyclicEnergyRefinement
open Lean.Grind

abbrev Triple := Nat × Nat × Nat
def perms : List Triple :=
  [(2,1,0),(2,0,1),(1,2,0),(1,0,2),(0,2,1),(0,1,2)]
def lexGE (oa ob ra rb : Nat) : Bool := decide (oa>ob ∨ (oa=ob ∧ ra≥rb))
def inside (o p : Triple) :=
  lexGE o.1 o.2.1 p.1 p.2.1 && lexGE o.2.1 o.2.2 p.2.1 p.2.2
def childCount (o : Triple) := (perms.filter (inside o)).length

/-- A monotone half-cube offset with unequal bits removes exactly
the corresponding inter-coordinate order restrictions. -/
theorem kuhnChildren :
    ([((0,0,0):Triple),(1,0,0),(1,1,0),(1,1,1)].map childCount)=[1,3,3,1] ∧
    ([((0,1,0):Triple),(0,0,1),(0,1,1),(1,0,1)].map childCount)=[0,0,0,0] := by
  decide +kernel

def eight (f : Fin 8 → Rat) := f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7
def parent (f : Fin 8 → Rat) := eight f / 2
theorem twoScales (f : Fin 8 → Fin 8 → Rat) :
    parent (fun i => parent (f i))=eight (fun i => eight (f i))/4 := by
  simp only [parent,eight]
  grind

theorem clockAndMetric (ell tau r : Rat) :
    8*(tau/2)*ell=4*tau*ell ∧ 8*(tau/2)^2*r=2*tau^2*r ∧
    4*((1/4):Rat)=1 ∧ 8*((1/2):Rat)^3=1 := by
  constructor
  · grind
  constructor
  · grind
  decide +kernel

/-- Finite analogue of the conditional energy disintegration. This
proves the sum-through-fibres norm identity by actual list recursion. -/
def mass {A : Type} : List (A × Rat) → (A→Rat) → Rat
  | [], _ => 0
  | (x,w)::xs, F => w*F x+mass xs F
theorem massAppend {A : Type} (u v : List (A×Rat)) (F : A→Rat) :
    mass (u++v) F=mass u F + mass v F := by
  induction u with
  | nil => simp only [List.nil_append,mass]; grind
  | cons p u h =>
    rcases p with ⟨x,w⟩
    simp only [List.cons_append,mass,h]
    grind

def weight {A : Type} (s : Rat) (u : List (A×Rat)) : List (A×Rat) :=
  u.map (fun p => (p.1,s*p.2))
theorem massWeight {A : Type} (s : Rat) (u : List (A×Rat)) (F : A→Rat) :
    mass (weight s u) F=s*mass u F := by
  induction u with
  | nil => simp [weight,mass]
  | cons p u h =>
    rcases p with ⟨x,w⟩
    simp only [weight,List.map_cons,mass] at *
    grind

def refine {A B : Type} (u : List (A×Rat)) (K : A→List (B×Rat)) :
    List (B×Rat) := u.flatMap (fun x => weight x.2 (K x.1))
theorem tower {A B : Type} (u : List (A×Rat)) (K : A→List (B×Rat))
    (F : B→Rat) : mass (refine u K) F=mass u (fun x => mass (K x) F) := by
  induction u with
  | nil => rfl
  | cons p u h =>
    rcases p with ⟨x,w⟩
    change mass (weight w (K x) ++ refine u K) F =
      w*mass (K x) F+mass u (fun a => mass (K a) F)
    rw [massAppend,massWeight,h]

theorem centeredGenerator (t lo hi phase : Rat)
    (h : phase=3*lo) (he : hi=4*lo) :
    t*hi-t*lo=t*phase := by grind

end LQG.Geometry.ALMDustCyclicEnergyRefinement
