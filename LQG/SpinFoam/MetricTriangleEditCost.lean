import Lean

/- Finite kernel components for the metric cost of matched spin-foam layers.
   The 3D tetrahedral projection, real measure and Regge interpretation are
   established in the companion analysis, not as Lean axioms. -/
namespace LQG.SpinFoam.MetricTriangleEditCost
open Lean.Grind

def matching : List (Nat × Nat) :=
  [(1,9),(2,10),(3,11),(4,12),(5,13),(6,7),(8,14)]
def incidence (e : Nat × Nat) : Bool :=
  decide (0 < e.1 ∧ e.1 < e.2 ∧ e.2 < 15) && ((e.1 &&& e.2)==e.1)
def load (x : Nat) : Nat :=
  (matching.filter (fun e => e.1==x || e.2==x)).length
theorem actualSevenEdges :
    matching.length=7 ∧ matching.all incidence=true ∧
    (List.range 14).all (fun n => load (n+1)==1)=true := by decide

def toggled (p q : Bool) : Nat := if p=q then 0 else 1

theorem pointTriangle (p q r : Bool) :
    toggled p r ≤ toggled p q + toggled q r := by
  cases p <;> cases q <;> cases r <;> decide

/-- Sampling the planar characteristic functions with arbitrary
    nonnegative integer area weights preserves their triangle inequality. -/
def distOn {T : Type} (pts : List T) (mass : T → Nat) (p q : T → Bool) : Nat :=
  (pts.map (fun x => mass x * toggled (p x) (q x))).sum

theorem maskTriangle {T : Type} (pts : List T) (mass : T → Nat) (p q r : T → Bool) :
    distOn pts mass p r ≤ distOn pts mass p q + distOn pts mass q r := by
  induction pts with
  | nil => simp [distOn]
  | cons x xs ih =>
    have hz := Nat.mul_le_mul_left (mass x) (pointTriangle (p x) (q x) (r x))
    simp only [Nat.mul_add] at hz
    change mass x * toggled (p x) (r x) + distOn xs mass p r ≤
      (mass x * toggled (p x) (q x) + distOn xs mass p q) +
      (mass x * toggled (q x) (r x) + distOn xs mass q r)
    omega

def pathCost (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pathCost c n+c n
theorem accumulatedEdits {T : Type} (pts : List T) (mass : T → Nat)
    (p : Nat → T → Bool) (c : Nat → Nat)
    (localBound : ∀ s, distOn pts mass (p s) (p (s+1)) ≤ c s) (k : Nat) :
    distOn pts mass (p 0) (p k) ≤ pathCost c k := by
  induction k with
  | zero =>
    simp [distOn,toggled,pathCost]
    clear localBound
    induction pts with
    | nil => rfl
    | cons x xs ih => simp [ih]
  | succ n ih =>
    have ht := maskTriangle pts mass (p 0) (p n) (p (n+1))
    have hc := localBound n
    simp only [pathCost]
    omega

variable {K : Type} [CommRing K]

/-- Four times the squared swept area at one endpoint of the common
    base, in a local spacelike tetrahedron; t is the transverse cosine. -/
def radialSquare (x y h k t : K) : K :=
    (x*k)^2 + (y*h)^2 - 2*x*y*h*k*t + (h*k)^2*(1-t^2)

theorem planarEndpointDecomposition (x y h k t : K) :
    2 * radialSquare x y h k t =
    (1+t) * (x*k-y*h)^2 + (1-t) * (x*k+y*h)^2 +
    2*(h*k)^2*(1-t^2) := by
  unfold radialSquare
  grind only

/-- Slice height in the triangle diagram. -/
theorem commonBaseProduct (u v l h : K) (hu : u*h+v*h=l) :
    (u+v)*h=l := by grind only

theorem equalAreaShearNumerator (a t : K) :
    (a+a)*(1+t)-2*a=2*a*t := by grind only

#print axioms actualSevenEdges
#print axioms accumulatedEdits
#print axioms planarEndpointDecomposition
end LQG.SpinFoam.MetricTriangleEditCost
