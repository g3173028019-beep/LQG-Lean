import Lean
/-! CP14: exact finite-star algebra of the all-lapse ordering-separation
test for the *two choices in ALM 2015*. Operator estimates and infinite
normalizable-kernel interpretation are in the accompanying note. -/
namespace LQG.Geometry.ALM2015SymmetricKernelSeparation
open Lean.Grind

/- Root block has dimension two. A true C-zero vector has projected
equation L₀ a + D b = 0. The finite-root symmetric residual is
L₀ a + ½D b = ½L₀ a, regardless of any higher-loop components. -/
structure Pair where
  x : Rat
  y : Rat
deriving DecidableEq

def add (a b : Pair) : Pair := ⟨a.x+b.x,a.y+b.y⟩
def smul (c : Rat) (a : Pair) : Pair := ⟨c*a.x,c*a.y⟩
def zero : Pair := ⟨0,0⟩
def sq (a : Pair) : Rat := a.x*a.x+a.y*a.y

theorem symmetricResidual (ell d : Pair) (h : add ell d=zero) :
    smul 2 (add ell (smul (1/2) d))=ell := by
  cases ell with
  | mk p q =>
    cases d with
    | mk r s =>
      have hp := congrArg Pair.x h
      have hq := congrArg Pair.y h
      simp only [add,zero] at hp hq
      simp [add,smul]
      constructor <;> grind

/-- Core Gram dimensions are exactly two. The real symmetric case
is displayed with denominators cleared; the Hermitian variant uses
realification (or the conjugate of the upper-right entry). -/
def gram (a b c : Rat) (u : Pair) : Pair :=
  ⟨a*u.x+b*u.y,b*u.x+c*u.y⟩

def detGram (a b c : Rat) := a*c-b*b

theorem gramAdjugate (a b c : Rat) (u : Pair) :
    gram c (-b) a (gram a b c u)=smul (detGram a b c) u := by
  cases u
  simp [gram,smul,detGram]
  constructor <;> grind

/-- If normalized low-spin root probability rho survives, then the
projection p onto ran(C_sym|H₀) cannot vanish. Bounds are expressed in
terms of squared constants, with denominators cleared; no positivity
or cancellation is assumed for the non-root Lorentzian matrices. -/
theorem positiveWitness (s a lo hi e rho p : Rat)
    (hs : 0<s) (hlo : 0<lo) (hr : 0<rho)
    (lower : s*lo*rho≤a)
    (upper : a≤s*(4*hi+e)*p) (hden : 0<4*hi+e) :
    lo*rho≤(4*hi+e)*p ∧ 0<p := by
  have h := Rat.le_trans lower upper
  have h1 : s*(lo*rho)≤s*((4*hi+e)*p) := by grind
  have h2 : lo*rho≤(4*hi+e)*p := by
    by_cases hh : lo*rho≤(4*hi+e)*p
    · exact hh
    · have hh' : (4*hi+e)*p<lo*rho := by grind
      have h3 := Rat.mul_lt_mul_of_pos_left hh' hs
      grind
  constructor
  · exact h2
  · by_cases hh : 0<p
    · exact hh
    · have hp : p≤0 := by grind
      have h3 := Rat.mul_le_mul_of_nonneg_left hp (Rat.le_of_lt hden)
      have h4 := Rat.mul_pos hlo hr
      grind

/-- Adding one auxiliary half-spin in the volume commutator cannot
increase the *joint* two-high-ray angular momentum above 2. Spins
are doubled. Triangle rule with total 1/2 is u≤v+1. If the shift
is on a low ray its sum with the other low ray is ≤3/2; if it is
on a high ray the two spectator half-spins have total ≤1. -/
theorem shiftedHighTriangle (u v : Nat) (onLow : Bool)
    (h : u≤v+1) (hl : v≤if onLow then 3 else 2) :
    u≤4 ∧ (onLow=false → u≤3) := by
  cases onLow <;> simp_all <;> omega

/-- Independent exact finite projections can be amplified without
assuming a tensor product decomposition of the entire unknown
physical kernel. Only each tested finite vector factors. -/
def survivingWeight : List Rat → Rat
  | [] => 1
  | p::ps => (1-p)*survivingWeight ps

theorem survivalNonneg (ps : List Rat) (bound : ∀ x∈ps, x≤1) :
    0≤survivingWeight ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := bound p (by simp)
    have ht := ih (by intro y hy; exact bound y (by simp [hy]))
    exact Rat.mul_nonneg (by grind : 0≤1-p) ht

theorem amplification (p0 : Rat) (ps : List Rat) (h0 : p0≤1)
    (bound : ∀ x∈ps, p0≤x ∧ x≤1) :
    survivingWeight ps≤(1-p0)^ps.length := by
  induction ps with
  | nil => simp [survivingWeight]
  | cons p ps ih =>
    obtain ⟨hp,hp'⟩ := bound p (by simp)
    have ht : ∀ y∈ps, p0≤y ∧ y≤1 := by
      intro y hy; exact bound y (by simp [hy])
    have hnon := survivalNonneg ps (by intro y hy; exact (ht y hy).2)
    have hmul := Rat.mul_le_mul_of_nonneg_right (by grind : 1-p≤1-p0) hnon
    have hpow := Rat.mul_le_mul_of_nonneg_left (ih ht) (by grind : 0≤1-p0)
    simp only [survivingWeight,List.length_cons,Semiring.pow_succ]
    grind

/-- Exact norm bookkeeping for projecting a product vector. The
orthogonal complement weight is a sum of its disjoint first-hit
events, not an assumption that the full solution space factors. -/
def firstWitness : List Rat → Rat
  | [] => 0
  | p::ps => p+(1-p)*firstWitness ps

theorem complementaryProduct (ps : List Rat) :
    firstWitness ps+survivingWeight ps=1 := by
  induction ps with
  | nil => simp [firstWitness,survivingWeight] <;> grind
  | cons p ps ih =>
    simp only [firstWitness,survivingWeight]
    grind

#print axioms symmetricResidual
#print axioms gramAdjugate
#print axioms positiveWitness
#print axioms shiftedHighTriangle
#print axioms amplification
#print axioms complementaryProduct
end LQG.Geometry.ALM2015SymmetricKernelSeparation
