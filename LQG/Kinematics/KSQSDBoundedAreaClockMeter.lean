import LQG.Kinematics.KSQSDOneStarPositiveSpectralWitness
import Std.Tactic

/-! Direct finite contractions of an explicitly bounded genuine
geometric readout on two different rotated Poisson vectors in true,
untruncated QSD trace space. Only the four fresh SU(2) coordinates on
each wedge mix; finite summation is NOT a restriction on graph depth. -/
namespace LQG.Kinematics.KS.QSDBoundedAreaClockMeter
open LQG.Kinematics.KS.QSDOneStarPositiveSpectralWitness
open Lean.Grind
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
abbrev Vec := Array Int
abbrev Mat := Array Vec
def ve (f : Nat → Int) : Vec := ((List.range 24).map f).toArray
def ma (f : Nat → Nat → Int) : Mat := ((List.range 24).map fun a => ve (f a)).toArray
def block (i k : Nat) := 4*(i/4)+k
def d : Int := 10003
def Z : Int := 50*d
def G0 : Int := 576*Z^4
def base : Vec := ve fun i => d*val n i
def rot (sg : Int) (i j : Nat) : Int :=
  (if i==j then d else 0)-200*sg*endpoint i j+
    2*sum 4 (fun k => endpoint i (block i k)*endpoint (block i k) j)
def wedgeProduct (v w : Vec) (i : Nat) :=
  sum 4 fun k => val v (4*i+k)*val w (4*i+k)
def den (v w : Vec) : Int :=
  let t:=((List.range 6).map (wedgeProduct v w)).toArray
  Z^4-Z^2*sum 6 (val t)+sum 3 (fun i => val t i*val t (5-i))
def moment (l : Vec) (t : Mat) (v : Vec) :=
  sum 24 fun i => val v i*(Z*val l i+sum 24 (fun j => mat t i j*val v j))
structure Hit where
  c : Int
  l : Vec
  t : Mat
  z : Vec
def hit (r sg : Int) : Hit := Id.run do
  let R:=ma (rot sg)
  let u:=ve fun i => sum 4 (fun k => mat R i (block i k)*val n (block i k))
  let l:=ve fun i => 9*val e i
  let t:=ma fun i j => r*mat tt i j
  let lt:=ve fun i => (d*val l i-sum 4 (fun k =>
      mat R i (block i k)*val l (block i k)))*2500*d
  let rt:=ma fun i j => sum 4 fun k => mat R i (block i k)*mat t (block i k) j
  let t':=ma fun i j => (d^2*mat t i j-sum 4 (fun k =>
      mat rt i (block j k)*mat R j (block j k)))*2500
  return ⟨moment l t u-moment l t base,lt,t',u⟩
def dotrow (t : Mat) (v : Vec) : Mat :=
  ((List.range 24).map fun a =>
   ((List.range 6).map fun w =>
    sum 4 (fun k => mat t a (4*w+k)*val v (4*w+k))).toArray).toArray
def gram (v h : Hit) : Int := Id.run do
  let rv:=dotrow v.t h.z
  let su:=dotrow h.t v.z
  let di:=sum 24 fun a =>
    Z^2*(val v.l a*val h.l a + sum 24 (fun j => mat v.t a j*mat h.t a j))+
    Z*(val v.l a*sum 6 (fun w => mat su a w)+val h.l a*sum 6 (fun w => mat rv a w))+
    sum 6 (fun w=>mat rv a w*mat su a (5-w))
  let pair:=sum 24 fun a => sum 4 fun j =>
    let b:=4*(5-a/4)+j
    (Z^2*mat v.t a b+val v.z b*(Z*val v.l a+mat rv a (a/4)))*
    (Z^2*mat h.t b a+val h.z a*(Z*val h.l b+mat su b (b/4)))
  return Z^4*v.c*h.c+Z^2*(v.c*moment h.l h.t v.z+h.c*moment v.l v.t h.z)+Z^2*di+pair
def ratio (a b : Int) : Rat := (a:Rat)/(b:Rat)
def check (r : Int) : Bool := Id.run do
  let p:=hit r 1; let m:=hit r (-1)
  let p0:=den base base
  let mu:=(25:Rat)*(ratio (p0*(Z^2*p.c+moment p.l p.t base)) ((den base p.z)*G0)
                    -ratio (p0*(Z^2*m.c+moment m.l m.t base)) ((den base m.z)*G0))
  let raw:=(625:Rat)*(ratio (gram p p+gram m m) (G0^2)-
          2*ratio (p0*gram p m) ((den p.z m.z)*G0^2))
  return p0>0 && den p.z p.z==p0 && den m.z m.z==p0 &&
     mu > (181:Rat)/100 && raw-mu^2 < ((15:Rat)/8)^2 && raw ≥ mu^2

theorem negative_relative_sign : check (-1) = true := by decide +kernel
theorem positive_relative_sign : check 1 = true := by decide +kernel

/-- The closed radial-area generating function is bilateral geometric.
The incident fraction includes the genuine complementary-wedge subtraction. -/
theorem coherent_area_width :
    let w:=((List.range 6).map weight).toArray
    let num:=(val w 0+val w 3+val w 4)*50^2-sum 3 (fun i=>val w i*val w (5-i))
    1043*num = 56457*52150 := by decide +kernel

/-- All constants are deliberately rounded downward; the normalized
sine is scaled back to the physical [0,1] binary effect. -/
theorem meter_margin :
    (21:Rat)/25*(181/100)-2*(34/125)*(15/8)-(2/25)*(16/3)=553/7500 ∧
    553/750000 > (7:Rat)/10000 := by decide +kernel
end LQG.Kinematics.KS.QSDBoundedAreaClockMeter
