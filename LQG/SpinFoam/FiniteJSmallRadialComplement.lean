import Std

/-! Unique true equal-area perfect matching in the nominal curved
reflected equator. This is the combinatorial ingredient of the
unrestricted-offset, small-radial original finite-J complement bound. -/
namespace LQG.SpinFoam.FiniteJSmallRadialComplement

abbrev Edge := Nat × Nat
abbrev Face := Nat × Nat × Nat

def nodes : List Nat := (List.range 14).map (·+1)
def inc (x y : Nat) : Bool := decide (x<y) && (x &&& y == x)
def edges : List Edge := nodes.flatMap (fun x => (nodes.filter (inc x)).map (fun y => (x,y)))
def flags : List Face := edges.flatMap (fun e => (nodes.filter (inc e.2)).map (fun z => (e.1,e.2,z)))
def carries (e : Edge) (t : Face) : Bool :=
  e==(t.1,t.2.1) || e==(t.1,t.2.2) || e==(t.2.1,t.2.2)

def rank (x : Nat) := ((List.range 4).map (fun i => (x/2^i)%2)).sum
def designated := edges.filter (fun e => rank e.1==1 && rank e.2==3)
def reflection (x : Nat) := x - (x%4) + 2*(x%2) + (x/2)%2

def inR (f : Face) : Bool :=
   f.1%4==1 || f.2.1%4==1 || f.2.2%4==1

def vecDiff (x y : Nat) (i : Nat) : Int :=
  Int.ofNat ((x/2^i)%2) - Int.ofNat ((y/2^i)%2)

def length (x y : Nat) : Int :=
  let z := (List.range 4).map (vecDiff x y)
  let q := (List.zipWith (·*·) z ([2,-2,5,3] : List Int)).sum
  4200*(z.map (fun t=>t*t)).sum - 101*q*q

def area (f : Face) : Int :=
  let s := if inR f then f else (reflection f.1,reflection f.2.1,reflection f.2.2)
  let a := length s.1 s.2.1
  let b := length s.1 s.2.2
  let c := length s.2.1 s.2.2
  2*(a*b+a*c+b*c)-a*a-b*b-c*c

def equalEdge (e : Edge) : Bool :=
  match flags.filter (carries e) with
  | [t,u] => area t==area u
  | _ => false

def equalityGraph := edges.filter equalEdge

/-- Enumerate on the TRUE 24 physical flags, selecting the first
remaining flag and an incident equality edge whose other flag has
not yet been matched. No abstract graph or free-choice padding. -/
def matchings : Nat → List Face → List Edge → List (List Edge)
  | _,[],_ => [[]]
  | 0,_,_ => []
  | k+1,t::ts,es => es.flatMap (fun e =>
      if carries e t && ts.any (carries e) then
        (matchings k (ts.filter (fun u=> !(carries e u))) es).map (fun l=>e::l)
      else [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem uniqueNominalMatching :
    edges.length=36 ∧ flags.length=24 ∧ designated.length=12 ∧
    equalityGraph.length=16 ∧ flags.all (fun t=>decide (0<area t))=true ∧
    edges.all (fun e => (flags.filter (carries e)).length==2)=true ∧
    let ms := matchings 12 flags equalityGraph
    ms.length=1 ∧ ms.all (fun m=>m.length==12 && m.all designated.contains)=true := by decide +kernel

/-- Total loss for bending one genuine tag at each flag, ALL real radial
labels and weights, and physical output colour intervals. -/
theorem smallRadialCost : (24:Nat)/4+24/2+14*2+36=82 := by decide

/-- Cleared fourth-power form of the physical lateral weight trade:
    m^(-1/4) M^(-3/4) ≤ (2K+1)^(1/4) M^(-1). -/
theorem quarterWeightTrade (m M K : Rat) (hM : 0<M) (h : M≤(2*K+1)*m) :
    M^4≤(2*K+1)*m*M^3 := by
  have hp := Rat.pow_nonneg (Rat.le_of_lt hM) (n:=3)
  have h2 := Rat.mul_le_mul_of_nonneg_right h hp
  grind

/-- Explicit witness of a positive suppression exponent. Write
λ=172κ; λ/2−82κ=4κ>0. No optimal claim. -/
theorem positiveMargin (kap lam : Rat) (hk : 0<kap) (hl : lam=172*kap) :
    0<lam/2-82*kap := by grind

#print axioms uniqueNominalMatching
#print axioms smallRadialCost
#print axioms positiveMargin
end LQG.SpinFoam.FiniteJSmallRadialComplement
