import LQG.Kinematics.KSQSDFullTetraAngularSymbol
import Std.Tactic

/-! Certificate on the full trace-monoid coherent vector, not a compression.
Tabulated T and -iX(T) are checked against the actual principal tensor,
and the finite grouped Gram sums enter the strictly positive-band bound. -/
namespace LQG.Kinematics.KS.QSDOneStarPositiveSpectralWitness
open LQG.Kinematics.KS.QSDFullTetraAngularSymbol
open Lean.Grind
set_option maxRecDepth 5000
def e : Array Int := #[0,-32,32,0,0,32,0,32,0,0,-32,-32,0,0,32,-32,0,-32,0,32,0,32,32,0]
def g : Array Int := #[0,-32,-32,64,0,0,0,0,0,0,0,0,0,-64,32,32,0,32,-64,32,0,0,0,0]
def n : Array Int := #[0,-17,7,11,0,15,0,15,0,0,-15,-15,0,-11,17,-7,0,-7,-11,17,0,15,15,0]
def tt : Array (Array Int) := #[
  #[-8,6,-6,0,4,-2,0,8,4,0,2,-8,4,0,-2,-8,4,2,0,8,-8,-6,-6,0],
  #[6,-8,0,0,2,8,1,-5,-8,2,5,7,-8,-2,-5,7,2,-8,-1,-5,6,8,2,0],
  #[-6,0,-8,0,8,5,2,7,-2,1,8,-5,-2,-1,-8,-5,8,-5,-2,7,-6,-2,-8,0],
  #[0,0,0,-8,0,-1,5,2,0,5,-1,2,0,5,-1,-2,0,-1,5,-2,0,0,0,0],
  #[4,2,8,0,-8,-6,0,-6,4,0,-8,2,4,0,8,2,-8,6,0,-6,4,-2,8,0],
  #[-2,8,5,-1,-6,-8,0,0,8,2,-7,-5,8,2,7,-5,-6,8,0,-2,-2,-8,5,1],
  #[0,1,2,5,0,0,-8,0,0,-5,2,-1,0,5,2,1,0,0,0,0,0,1,-2,5],
  #[8,-5,7,2,-6,0,0,-8,-2,-1,-5,8,-2,-1,5,8,-6,2,0,-8,8,5,7,-2],
  #[4,-8,-2,0,4,8,0,-2,-8,0,6,6,-8,0,-6,6,4,-8,0,-2,4,8,-2,0],
  #[0,2,1,5,0,2,-5,-1,0,-8,0,0,0,0,0,0,0,2,5,1,0,2,-1,-5],
  #[2,5,8,-1,-8,-7,2,-5,6,0,-8,0,6,0,8,-2,-8,7,2,-5,2,-5,8,-1],
  #[-8,7,-5,2,2,-5,-1,8,6,0,0,-8,6,0,2,-8,2,5,-1,8,-8,-7,-5,2],
  #[4,-8,-2,0,4,8,0,-2,-8,0,6,6,-8,0,-6,6,4,-8,0,-2,4,8,-2,0],
  #[0,-2,-1,5,0,2,5,-1,0,0,0,0,0,-8,0,0,0,2,-5,1,0,-2,1,-5],
  #[-2,-5,-8,-1,8,7,2,5,-6,0,8,2,-6,0,-8,0,8,-7,2,5,-2,5,-8,-1],
  #[-8,7,-5,-2,2,-5,1,8,6,0,-2,-8,6,0,0,-8,2,5,1,8,-8,-7,-5,-2],
  #[4,2,8,0,-8,-6,0,-6,4,0,-8,2,4,0,8,2,-8,6,0,-6,4,-2,8,0],
  #[2,-8,-5,-1,6,8,0,2,-8,2,7,5,-8,2,-7,5,6,-8,0,0,2,8,-5,1],
  #[0,-1,-2,5,0,0,0,0,0,5,2,-1,0,-5,2,1,0,0,-8,0,0,-1,2,5],
  #[8,-5,7,-2,-6,-2,0,-8,-2,1,-5,8,-2,1,5,8,-6,0,0,-8,8,5,7,2],
  #[-8,6,-6,0,4,-2,0,8,4,0,2,-8,4,0,-2,-8,4,2,0,8,-8,-6,-6,0],
  #[-6,8,-2,0,-2,-8,1,5,8,2,-5,-7,8,-2,5,-7,-2,8,-1,5,-6,-8,0,0],
  #[-6,2,-8,0,8,5,-2,7,-2,-1,8,-5,-2,1,-8,-5,8,-5,2,7,-6,0,-8,0],
  #[0,0,0,0,0,1,5,-2,0,-5,-1,2,0,-5,-1,-2,0,1,5,2,0,0,0,-8]
]
def hh : Array (Array Int) := #[
  #[0,6,6,-12,10,12,8,4,-10,8,12,4,0,0,-2,2,0,-2,0,2,0,6,-6,0],
  #[6,-12,0,-6,-12,-4,3,-13,-2,4,-11,15,-2,10,-8,0,2,0,6,-8,14,8,14,0],
  #[6,0,12,6,-2,11,-4,-15,-12,-3,4,13,2,-6,0,8,-2,8,-10,0,14,14,8,0],
  #[-12,-6,6,0,2,-1,1,4,2,-1,1,-4,0,0,6,-10,0,-6,0,10,-4,-4,-4,0],
  #[10,-12,-2,2,0,0,0,0,0,0,0,0,-10,-2,2,12,0,-14,4,-14,0,0,0,0],
  #[12,-4,11,-1,0,0,0,0,0,0,0,0,-4,-4,15,13,-6,-8,4,-14,0,0,0,0],
  #[8,3,-4,1,0,0,0,0,0,0,0,0,-8,-1,4,-3,0,0,0,0,0,0,0,0],
  #[4,-13,-15,4,0,0,0,0,0,0,0,0,-12,1,-11,4,6,-14,4,-8,0,0,0,0],
  #[-10,-2,-12,2,0,0,0,0,0,0,0,0,0,4,-14,-14,10,2,-2,12,0,0,0,0],
  #[8,4,-3,-1,0,0,0,0,0,0,0,0,0,0,0,0,-8,-4,1,3,0,0,0,0],
  #[12,-11,4,1,0,0,0,0,0,0,0,0,-6,-4,8,14,-4,-15,4,-13,0,0,0,0],
  #[4,15,13,-4,0,0,0,0,0,0,0,0,6,-4,14,8,-12,11,-1,-4,0,0,0,0],
  #[0,-2,2,0,-10,-4,-8,-12,0,0,-6,6,0,12,-6,-6,0,2,0,-2,10,4,12,8],
  #[0,10,-6,0,-2,-4,-1,1,4,0,-4,-4,12,0,-6,6,0,10,0,-6,-2,-4,1,-1],
  #[-2,-8,0,6,2,15,4,-11,-14,0,8,14,-6,-6,-12,0,2,0,-10,8,12,13,4,-3],
  #[2,0,8,-10,12,13,-3,4,-14,0,14,8,-6,6,0,12,-2,-8,6,0,2,15,-11,4],
  #[0,2,-2,0,0,-6,0,6,10,-8,-4,-12,0,0,2,-2,0,-6,12,-6,-10,-12,-4,-8],
  #[-2,0,8,-6,-14,-8,0,-14,2,-4,-15,11,2,10,0,-8,-6,12,6,0,12,4,13,-3],
  #[0,6,-10,0,4,4,0,4,-2,1,4,-1,0,0,-10,6,12,6,0,-6,-2,1,-4,-1],
  #[2,-8,0,10,-14,-14,0,-8,12,3,-13,-4,-2,-6,8,0,-6,0,-6,-12,2,-11,15,4],
  #[0,14,14,-4,0,0,0,0,0,0,0,0,10,-2,12,2,-10,12,-2,2,0,0,0,0],
  #[6,8,14,-4,0,0,0,0,0,0,0,0,4,-4,13,15,-12,4,1,-11,0,0,0,0],
  #[-6,14,8,-4,0,0,0,0,0,0,0,0,12,1,4,-11,-4,13,-4,15,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,8,-1,-3,4,-8,-3,-1,4,0,0,0,0]
]
def val (v : Array Int) (i : Nat) := v.getD i 0
def mat (v : Array (Array Int)) (i j : Nat) := val (v.getD i #[]) j
def sum (k : Nat) (f : Nat → Int) := (List.range k).foldl (fun s i => s + f i) 0
def comp (w : Nat) := 5-w
def across (a k : Nat) := 4*comp (a/4)+k
def scale : Int := 50

/-- The uncached formula is independently checked first. -/
def gradients : Array M := #[
  ⟨⟨-2,2,0⟩,⟨-2,0,0⟩,⟨0,2,0⟩⟩,
  ⟨⟨1,-3,0⟩,⟨1,-1,-2⟩,⟨0,-2,-2⟩⟩,
  ⟨⟨-3,1,0⟩,⟨-2,0,-2⟩,⟨-1,1,-2⟩⟩,
  ⟨⟨0,0,4⟩,⟨-1,-1,2⟩,⟨-1,-1,2⟩⟩,
  ⟨⟨2,0,0⟩,⟨2,0,2⟩,⟨0,0,2⟩⟩,
  ⟨⟨1,2,1⟩,⟨1,0,3⟩,⟨0,2,2⟩⟩,
  ⟨⟨1,2,-1⟩,⟨0,4,0⟩,⟨1,2,-1⟩⟩,
  ⟨⟨2,-2,0⟩,⟨3,0,1⟩,⟨1,-2,1⟩⟩,
  ⟨⟨0,-2,0⟩,⟨0,0,-2⟩,⟨0,-2,-2⟩⟩,
  ⟨⟨2,1,-1⟩,⟨2,1,-1⟩,⟨4,0,0⟩⟩,
  ⟨⟨2,1,1⟩,⟨2,0,2⟩,⟨0,1,3⟩⟩,
  ⟨⟨-2,2,0⟩,⟨-2,1,1⟩,⟨0,3,1⟩⟩,
  ⟨⟨0,-2,0⟩,⟨0,0,-2⟩,⟨0,-2,-2⟩⟩,
  ⟨⟨-2,-1,-1⟩,⟨2,-1,-1⟩,⟨0,0,0⟩⟩,
  ⟨⟨-2,-1,1⟩,⟨-2,0,-2⟩,⟨0,-1,-1⟩⟩,
  ⟨⟨-2,2,0⟩,⟨-2,-1,1⟩,⟨0,1,1⟩⟩,
  ⟨⟨2,0,0⟩,⟨2,0,2⟩,⟨0,0,2⟩⟩,
  ⟨⟨-1,-2,1⟩,⟨-1,0,-1⟩,⟨0,-2,-2⟩⟩,
  ⟨⟨-1,-2,-1⟩,⟨0,0,0⟩,⟨-1,2,-1⟩⟩,
  ⟨⟨2,-2,0⟩,⟨1,0,1⟩,⟨-1,-2,1⟩⟩,
  ⟨⟨-2,2,0⟩,⟨-2,0,0⟩,⟨0,2,0⟩⟩,
  ⟨⟨-1,1,0⟩,⟨-1,-1,2⟩,⟨0,2,2⟩⟩,
  ⟨⟨-1,1,0⟩,⟨-2,0,-2⟩,⟨1,1,-2⟩⟩,
  ⟨⟨0,0,0⟩,⟨1,-1,-2⟩,⟨1,-1,2⟩⟩
]

def gx (i : Nat) := gradients.getD i ⟨z,z,z⟩
theorem actual_gradients :
    (List.range 24).all (fun a => gx a == grad8 (a/4) (a%4)) = true := by decide
def checkedTRow (a : Nat) := (List.range 24).all fun b =>
  mixed (gx a) (gx b) == 2 * mat tt a b
theorem actual_t_tables : (List.range 24).all checkedTRow = true := by decide

/-- (-iX) follows the genuine left or opposite-right fundamental endpoint. -/
def endpoint (a b : Nat) : Int := Id.run do
  let w:=a/4
  if w != b/4 || !(w==0 || w==3 || w==4) then return 0
  let s : Int := if w==0 then -1 else 1
  let h:=a%4; let k:=b%4
  if h==0 then return if k==0 then 0 else -s
  if k==0 then return s
  return atv (cross ⟨1,1,1⟩ (unit (k-1))) (h-1)

def checkedHRow (a : Nat) := (List.range 24).all fun b =>
  mat hh a b ==
   sum 4 (fun k => endpoint a (4*(a/4)+k)*mat tt (4*(a/4)+k) b +
                   mat tt a (4*(b/4)+k)*endpoint b (4*(b/4)+k))
theorem actual_geometric_current :
    (List.range 24).all (fun a => val g a ==
      sum 4 (fun k => endpoint a (4*(a/4)+k)*val e (4*(a/4)+k))) = true ∧
    (List.range 24).all checkedHRow = true := by decide

structure Coeff where
  l : Array Int
  t : Array (Array Int)
def E : Coeff := ⟨e,#[]⟩
def T : Coeff := ⟨#[],tt⟩
def G : Coeff := ⟨g,#[]⟩
def H : Coeff := ⟨#[],hh⟩
def rz (s : Coeff) (a w : Nat) :=
  sum 4 (fun k => mat s.t a (4*w+k)*val n (4*w+k))
def meanN (s : Coeff) := sum 24 fun a =>
  val n a*(scale*val s.l a + sum 6 (rz s a))
def side (s : Coeff) (a b : Nat) :=
  scale^2*mat s.t a b + val n b*(scale*val s.l a + rz s a (a/4))
def innerN (x y : Coeff) (a : Nat) :=
  scale^2*(val x.l a*val y.l a + sum 24 (fun b => mat x.t a b*mat y.t a b))+
  scale*(val x.l a*sum 6 (rz y a)+val y.l a*sum 6 (rz x a))+
  sum 6 (fun w => rz x a w*rz y a (comp w))
def gramN (x y : Coeff) :=
  sum 24 fun a =>
    scale^2*innerN x y a +
     sum 4 (fun k => side x a (across a k)*side y (across a k) a)
def mn : Int := 64*50^2
def gn : Int := 64^2*50^4

theorem four_means : 50*meanN E=81*mn ∧ 16000*meanN T=(-801)*mn ∧
    25*meanN G=24*mn ∧ 5000*meanN H=1089*mn := by decide

theorem energy_gram : 125*gramN E E=429*gn ∧
    50000*gramN E T=(-14499)*gn ∧ 125000*gramN T T=481899*gn := by decide

theorem current_gram : 2*gramN G G=9*gn ∧
    3200*gramN G H=243*gn ∧ 64000*gramN H H=479487*gn := by decide

theorem coefficient_bounds :
    2*sum 24 (fun a => (val g a)^2)=9*64^2 ∧
    512*sum 24 (fun a => sum 24 fun b => (mat hh a b)^2)=2985*64^2 := by decide

def weight (w : Nat) := sum 4 (fun k => (val n (4*w+k))^2)
theorem convergent_trace_series :
    (50^4 : Int) - 50^2*sum 6 weight +
       sum 3 (fun i => weight i*weight (comp i)) = 52150 := by decide

section ordered
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

/-- One-sided tail bound in division-free form; r is a lower spectral gap
from the mean and v the variance. The factor 23/25 is not an assumption
that the true coherent vector already has positive energy. -/
theorem tail_below_eight_percent (q r v : R) (h0 : 0≤q) (hv : 0≤v)
    (hc : q*(v+r^2) ≤ v) (hsep : 23*v<2*r^2) : 25*q ≤ 2 := by
  by_cases h : 25*q ≤ 2
  · exact h
  · have ha : 0 < 25*q-2 := by grind
    have hb : 0 < v+r^2 := by grind
    have hprod:=OrderedRing.mul_pos ha hb
    grind

/-- Projection tail Q (possibly a smooth positive contraction) decomposes
as q times the coherent unit vector plus an orthogonal remainder whose
squared norm is at most q(1-q). -/
theorem tail_orthogonal_margin (q : R) (hq : 0≤q) (h : 25*q≤2) :
    15625*q*(1-q) ≤ 1156 := by
  have a : 0 ≤ 2-25*q := by grind
  have b : 0 ≤ 23-25*q := by grind
  have hh:=OrderedRing.mul_nonneg a b
  grind

/-- Exact normalized positive squared-clock current after including the
full negative tail and all true mixed two-arc coefficients. -/
theorem positive_filtered_current (c q w sigma B lower : R)
    (hc : 187 ≤ 100*c) (hq : 0≤q) (hqu : 25*q≤2)
    (hw : 0≤w) (hwu : 125*w≤34) (hs : 0≤sigma) (hsu : 100*sigma≤193)
    (hb : 3*B≤16) (h : (1-2*q)*c-2*w*sigma-B*q ≤ lower) :
    3533 ≤ 37500*lower := by
  have aa:=OrderedRing.mul_nonneg (show 0≤1-2*q by grind)
             (show 0≤100*c-187 by grind)
  have bb:=OrderedRing.mul_nonneg hq (show 0≤16-3*B by grind)
  have cc:=OrderedRing.mul_nonneg hw (show 0≤193-100*sigma by grind)
  grind
end ordered
end LQG.Kinematics.KS.QSDOneStarPositiveSpectralWitness
