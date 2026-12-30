import Lean

/- Finite parts only: actual first radial Lorentz hinge, the two-rectangle
   transport identity, and the hyperbolic composition algebra. The integral
   stationary-phase conclusion and the inverse-hyperbolic estimates are in
   the analytical note; neither is smuggled in as a Lean axiom. -/
namespace LQG.SpinFoam.GeometricHingeBoundaryLock

def add (a b : Nat) := (a+b)%1009
def sub (a b : Nat) := (a+1009-b%1009)%1009
def mul (a b : Nat) := (a*b)%1009
def inv (x : Nat) : Nat :=
  let x2 := mul x x
  let x4 := mul x2 x2
  let x8 := mul x4 x4
  let x16 := mul x8 x8
  let x32 := mul x16 x16
  let x64 := mul x32 x32
  let x128 := mul x64 x64
  let x256 := mul x128 x128
  let x512 := mul x256 x256
  [x512,x256,x128,x64,x32,x8,x4,x2,x].foldl mul 1

/-- Gram entries for the six flags at the real P--1 boundary edge. Each
    upper-triangular row is in basis (1,M,pair,triple) based at P, first
    for the flat metric, second for its on-shell directional strain. -/
def rows : List (List Nat × List Nat) := [
  ([576,633,921,142,949,4,762,465,833,285],[0,539,999,0,773,993,640,0,0,0]),
  ([576,633,921,27,949,4,131,465,649,857],[0,539,999,0,773,993,59,0,0,0]),
  ([576,633,806,142,949,382,762,120,603,285],[0,539,0,0,773,420,640,0,0,0]),
  ([576,633,806,921,949,382,509,120,281,466],[0,539,0,505,773,420,424,0,505,1]),
  ([576,633,691,27,949,760,131,830,235,857],[0,539,0,0,773,410,59,0,0,0]),
  ([576,633,691,921,949,760,509,830,97,466],[0,539,0,505,773,410,424,0,505,1])
]

def ix (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  (if a==0 then 0 else if a==1 then 4 else if a==2 then 7 else 9)+(b-a)
def coord (g : List Nat) (i j : Nat) := g.getD (ix i j) 0
def eval2 (g u v : List Nat) :=
  (List.range 4).foldl (fun s i =>
    (List.range 4).foldl (fun w j => add w (mul (u.getD i 0)
        (mul (v.getD j 0) (coord g i j)))) s) 0
def wedge (entry : List Nat × List Nat) : Nat × Bool :=
  let g := entry.1
  let dg := entry.2
  let a := coord g 0 0
  let b := coord g 0 1
  let d := coord g 1 1
  let det := sub (mul a d) (mul b b)
  let proj := fun (i : Nat) =>
    let c := coord g 0 i
    let f := coord g 1 i
    [mul (inv det) (sub (mul b f) (mul d c)),
     mul (inv det) (sub (mul b c) (mul a f)),
     if i==2 then 1 else 0, if i==3 then 1 else 0]
  let u := proj 2
  let v := proj 3
  let uu := eval2 g u u
  let uv := eval2 g u v
  let vv := eval2 g v v
  let correction := mul 505 (mul uv
    (add (mul (eval2 dg u u) (inv uu)) (mul (eval2 dg v v) (inv vv))))
  (mul 20 (sub (eval2 dg u v) correction),
    [det,uu,vv].all (fun z => mul z (inv z) == 1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem primaryRadialWitness :
   (rows.map (fun row => (wedge row).1)).foldl add 0 = 111 ∧
   rows.all (fun row => (wedge row).2) = true := by decide

/-- The two central face loops can be based in their common actual tetra.
    Multiplying them cancels the shared half-rung and gives the outer loop;
    this does not identify holonomies up to abelian addition. -/
theorem ladderSplice {G : Type} (op : G → G → G) (e : G)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (unit : ∀ x, op e x=x)
    (p l iq q r ip : G) (cancel : op iq q=e) :
    op (op p (op l iq)) (op q (op r ip)) = op p (op (op l r) ip) := by
  calc
    _ = op p (op l (op iq (op q (op r ip)))) := by simp only [assoc]
    _ = op p (op l (op r ip)) := by rw [← assoc iq q _, cancel, unit]
    _ = _ := by rw [assoc l r ip]

open Lean.Grind
variable {K : Type} [CommRing K]

/-- Excess of the time-time entry of the composed boosts above an exact
    collinear cancellation at the same magnitudes. -/
theorem twistDefect (c₁ c₂ s₁ s₂ d : K) :
    (c₁*c₂+s₁*s₂*d) - (c₁*c₂-s₁*s₂) = (1+d)*s₁*s₂ := by grind only

theorem boostDifferenceShell (c₁ c₂ s₁ s₂ : K) :
    (c₁*c₂-s₁*s₂)^2-(s₁*c₂-c₁*s₂)^2 =
    (c₁^2-s₁^2)*(c₂^2-s₂^2) := by grind only

def nodes : List Nat := (List.range 14).map (·+1)
def inc (a b : Nat) := decide (a<b) && ((a &&& b)==a)
def flags : List (Nat × Nat × Nat) := nodes.flatMap fun a =>
  (nodes.filter (inc a)).flatMap fun b => (nodes.filter (inc b)).map fun c => (a,b,c)
def pairs : List Nat := [3,5,6,9,10,12]
def inFlag (x : Nat) (f : Nat × Nat × Nat) := x==f.1 || x==f.2.1 || x==f.2.2
theorem capCensus : flags.length=24 ∧ nodes.length=14 ∧
    flags.all (fun f => (pairs.filter (fun x => inFlag x f)).length == 1) = true ∧
    pairs.length=6 := by decide
theorem aliasCount (k : Nat) (h : 14 ≤ 2*k) : 7 ≤ k := by omega
theorem rationalRapidityGuard :
  (2*523+100)*137*2000 < 6283*500*100 ∧
  202^2*4 < 9*(101-39)*(404-39) := by decide

#print axioms primaryRadialWitness
#print axioms ladderSplice
end LQG.SpinFoam.GeometricHingeBoundaryLock
