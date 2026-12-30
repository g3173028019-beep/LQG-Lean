import LQG.SpinFoam.ArbitraryExtremeFiniteMatching
import LQG.SpinFoam.ArbitraryMiddleFiniteMatching

/- Exact coarea witness on the ORIGINAL matched edge and middle-square
incidence. The bound applies to arbitrarily different large spins.
The physical convolution/analytic transfer argument is in the companion note. -/
namespace LQG.SpinFoam.DoubleHotFiniteCutPressure
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.MacroParitySchmidtEscape (middleV lowEdges)
open LQG.SpinFoam.ArbitraryExtremeFiniteMatching (extremeV atV)

def bitOf : Nat → Nat
 | 1 => 1 | 2 => 2 | 4 => 4 | 8 => 8
 | 14 => 16 | 13 => 32 | 11 => 64 | 7 => 128
 | _ => 0
def edgeMasks : List Nat := [33,65,129,18,66,130,20,36,132,24,40,72]
def faceMasks : List Nat := [195,165,105,150,90,60]
def starMasks : List Nat := [225,210,180,120,30,45,75,135]
def physicalEdgeMasks : List Nat := matched.map (fun e => bitOf e.1 ||| bitOf e.2)
def physicalFaceMasks : List Nat := middleV.map (fun c => (lowEdges c).foldl
    (fun a e => a ||| bitOf e.1 ||| bitOf e.2) 0)
def physicalStarMasks : List Nat := extremeV.map (fun v => (matched.filter (atV v)).foldl
    (fun a e => a ||| bitOf e.1 ||| bitOf e.2) (bitOf v))
def sameMasks (a b : List Nat) : Bool :=
  a.length==b.length && a.all b.contains && b.all a.contains
theorem actual_matched_cube :
    sameMasks edgeMasks physicalEdgeMasks=true ∧
    sameMasks faceMasks physicalFaceMasks=true ∧
    sameMasks starMasks physicalStarMasks=true := by decide +kernel

/-- Bounded 8-bit popcount, verified against the original eight bits. -/
def pc (s : Nat) : Nat :=
  let u:=s-((s>>>1) &&& 85)
  let v:=(u &&& 51)+((u>>>2) &&& 51)
  (v+(v>>>4)) &&& 15
theorem bit_count_certificate :
  (List.range 256).all (fun s => pc s ==
    ((List.range 8).filter (fun i => ((s>>>i) &&& 1)==1)).length)=true := by
  decide +kernel

/-- Only these middle stars have positive raw residual. Others cost
nothing. For each selected star a half-power is assigned per hot neighbour. -/
def paid (h f : Nat) : Bool :=
  let p:=pc (h &&& f &&& 15)
  let q:=pc (h &&& f &&& 240)
  decide (12+3*p*q<7*(p+q))
def physicalCut (s : Nat) : Nat :=
  (edgeMasks.filter (fun e => pc (s &&& e)==1)).length
def accepted (h : Nat) : Bool :=
  decide (pc h<4) || (pc h==4 && !(starMasks.contains h) && !(faceMasks.contains h))
def cutCertificate (h : Nat) : Bool :=
  let activeF:=faceMasks.filter (paid h)
  (List.range (h+1)).all (fun s =>
    if (s &&& h)==s then
      decide (3*pc s+2*(activeF.map (fun f => pc (s &&& f))).sum ≤ 4*physicalCut s)
    else true)

/- Every actual dyadic level set of every accepted full mask pays at
least one quarter of a power per surviving extreme. This is a finite
kernel proof, not an optimization sampled at chosen log-spins. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem certified_all_accepted_cuts :
    (List.range 256).all (fun h => !(accepted h) || cutCertificate h)=true := by
  decide +kernel

theorem mask_census :
  ((List.range 256).filter accepted).length=149 ∧
  ((List.range 256).filter (fun h => pc h==4 && accepted h)).length=56 ∧
  ((List.range 256).filter (fun h => pc h==4)).length=70 := by decide +kernel

/-- Opposite flags after the exact matched-band and true rank cost. -/
theorem double_hot_gradient (x z : Int) (hz : z≤x) :
  -3*x+z = -(x+z)-2*(x-z) := by omega

/-- The middle charge can be paid by 1/2 per incident hot extreme for
ALL possibilities, not just one side of the square. -/
theorem middle_score_options :
  (List.range 3).all (fun p => (List.range 3).all (fun q =>
    let k: Int := (p: Int)+(q: Int)
    let g: Int := -12+7*k-3*(p: Int)*(q: Int)
    decide (g≤0 ∨ g=k)))=true := by decide +kernel

#print axioms actual_matched_cube
#print axioms bit_count_certificate
#print axioms certified_all_accepted_cuts
#print axioms mask_census
#print axioms double_hot_gradient
#print axioms middle_score_options
end LQG.SpinFoam.DoubleHotFiniteCutPressure
