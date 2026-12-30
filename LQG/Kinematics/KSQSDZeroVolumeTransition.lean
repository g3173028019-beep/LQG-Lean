/-! Original ordinary QSD I Euclidean one-arc action on the
genuine four-ray (1/2,1/2,1/2,3/2) zero-volume singlet.
Exact integer tensor action in a rational spin basis, metric
weights 1/binomial(2j,k). Larger finite tensor identities use
native_decide (Lean native compiler trust); pole arithmetic uses
decide +kernel. No angular channel truncation
before selecting the non-erasing output spins. -/
namespace LQG.Kinematics.KS.QSDZeroVolumeTransition
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev Vec := Array Int
def N : Nat := 128
def mkV (f : Nat → Int) : Vec := ((List.range N).map f).toArray
def atV (v : Vec) (r : Nat) : Int := v[r]!
def stride (k : Nat) : Nat := #[64,32,16,4,2,1][k]!
def ns (k : Nat) : Nat := if k=3 then 3 else 1
def digit (r k : Nat) : Nat := (r/stride k)%(ns k+1)
def row (r k axis : Nat) (dual : Bool) : List (Nat × Int) :=
  let m := digit r k
  let n := ns k
  let d := stride k
  if axis=2 then
    [(r,(if dual then -1 else 1)*((n:Int)-2*(m:Int)))]
  else
    (if m<n then [(r+d,((m+1:Nat):Int)*(if axis=1 || dual then -1 else 1))] else []) ++
    (if m>0 then [(r-d,((n-m+1:Nat):Int)*(if axis=0 && dual then -1 else 1))] else [])

def xyz (v : Vec) (r i j k : Nat) (dual : Bool) : Int :=
  ((row r i 0 (dual && (i==4))).map fun x =>
    ((row x.1 j 1 (dual && (j==4))).map fun y =>
      ((row y.1 k 2 (dual && (k==4))).map fun z =>
        x.2*y.2*z.2*atV v z.1).sum).sum).sum

def triple (v : Vec) (r i j k : Nat) (dual : Bool) : Int :=
    xyz v r i j k dual - xyz v r i k j dual - xyz v r j i k dual
      + xyz v r j k i dual + xyz v r k i j dual - xyz v r k j i dual

/-- Q=i A/8. The true temporary spinor is grouped with the
specified original germ; the other final angular factor is
a dummy fixed column at this step. -/
def applyA (k : Nat) (v : Vec) : Vec := mkV fun r =>
    triple v r 0 1 2 false - triple v r 0 1 3 false +
      triple v r 0 2 3 false - triple v r 1 2 3 false +
    (if k=2 then triple v r 0 1 4 false + triple v r 0 4 3 false -
                                  triple v r 1 4 3 false
     else if k=3 then -triple v r 0 1 4 false + triple v r 0 2 4 false -
                                   triple v r 1 2 4 false else 0)
def scaleV (c : Int) (v : Vec) := mkV fun r => c*atV v r

/-- Twice the normalized old singlet times the specified
temporary spinor column. The 3/2 carrier is in rational basis. -/
def root (a : Nat) : Vec := mkV fun r =>
  let s := digit r 0+digit r 1+digit r 2
  if digit r 3==3-s && digit r 4==a && digit r 5==0
  then if s%2==0 then 1 else -1 else 0

def weightNormThree (v : Vec) : Int :=
  ((List.range N).map fun r =>
    atV v r*atV v r*(if digit r 3==0 || digit r 3==3 then 3 else 1)).sum

def total (v : Vec) (axis : Nat) (legs : List Nat) (dual : Bool) : Vec :=
  mkV fun r => (legs.map fun k =>
    ((row r k axis (dual && (k==4))).map fun x=>x.2*atV v x.1).sum).sum

theorem sourceNorm : weightNormThree (root 0)=12 := by native_decide
theorem sourceGauss : (List.range 3).all
    (fun a=>total (root 0) a [0,1,2,3] false == scaleV 0 (root 0))=true := by native_decide
theorem oldZeroVolume : applyA 9 (root 0)=scaleV 0 (root 0) := by native_decide
theorem otherComplement0 : applyA 3 (root 0)=scaleV 0 (root 0) := by native_decide
theorem otherComplement1 : applyA 3 (root 1)=scaleV 0 (root 1) := by native_decide

def col0a : Vec := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def col0r : Vec := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, -432, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, -264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, -264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -240, 0, 480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def col0ar : Vec := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8784, 0, -8784, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8784, 0, 8784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8784, 0, 8784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8784, 0, -8784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem col0A : applyA 2 (root 0)=col0a := by native_decide
theorem col0R : applyA 2 col0a=scaleV (-1) col0r := by native_decide
theorem col0AR : applyA 2 col0r=col0ar := by native_decide
theorem col0Rpole : applyA 2 col0ar=scaleV (-732) col0r := by native_decide
def col1a : Vec := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def col1r : Vec := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -480, 0, 240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0, -216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0, -216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -192, 0, 432, 0, 0, 0, 0, 0, 0, 0, 0, 0, -48, 0, -192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def col1ar : Vec := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8784, 0, -8784, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8784, 0, 8784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8784, 0, 8784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8784, 0, -8784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem col1A : applyA 2 (root 1)=col1a := by native_decide
theorem col1R : applyA 2 col1a=scaleV (-1) col1r := by native_decide
theorem col1AR : applyA 2 col1r=col1ar := by native_decide
theorem col1Rpole : applyA 2 col1ar=scaleV (-732) col1r := by native_decide
/-- Fresh fundamental Haar matrix coefficient, with
the traceless (U-U^-1) contraction. Leg 4 is dual and
leg 5 ordinary; denominator 256 before the volume power. -/
def tracefree : Vec := mkV fun r =>
  let a:=digit r 4
  let b:=digit r 5
  let base:=r-a*2-b
  let v:=if a==0 then col0r else col1r
  2*atV v (base+2*b) -
    if a==b then atV col0r base+atV col1r (base+2) else 0

def twoAction (v : Vec) (r i j axis : Nat) : Int :=
   ((row r i axis (i==4)).map fun x =>
      ((row x.1 j axis (j==4)).map fun y=>x.2*y.2*atV v y.1).sum).sum
def fourTriplet (v : Vec) (i j : Nat) : Vec := mkV fun r =>
    3*atV v r+twoAction v r i j 0-twoAction v r i j 1+twoAction v r i j 2

/-- Output signed volume with genuine total spin on each ray,
including the two new radial endpoint spinors. -/
def outA (v : Vec) : Vec := mkV fun r =>
    triple v r 0 1 2 true + triple v r 0 5 2 true +
      triple v r 4 1 2 true + triple v r 4 5 2 true -
      triple v r 0 1 3 true - triple v r 0 5 3 true -
      triple v r 4 1 3 true - triple v r 4 5 3 true +
      triple v r 0 2 3 true + triple v r 4 2 3 true -
      triple v r 1 2 3 true - triple v r 5 2 3 true

def output0 : Vec := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 384, 0, 0, -192, 0, 0, 192, 0, 0, 0, 0, 0, -864, 0, 0, 672, 0, 0, -672, 0, 0, 480, 0, 0, 0, 0, 0, 0, 48, 0, 0, -240, 0, 0, 240, 0, 0, -432, 0, 0, 432, 0, 0, -240, 0, 0, 240, 0, 0, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, -240, 0, 0, 240, 0, 0, -432, 0, 0, 432, 0, 0, -240, 0, 0, 240, 0, 0, -48, 0, 0, 0, 0, 0, 0, -480, 0, 0, 672, 0, 0, -672, 0, 0, 864, 0, 0, 0, 0, 0, -192, 0, 0, 192, 0, 0, -384, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def output1 : Vec := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 288, 0, 0, 480, 0, 0, 768, 0, 0, 0, 0, 0, -2208, 0, 0, 1440, 0, 0, -2688, 0, 0, 1920, 0, 0, 0, 0, 0, 0, 1440, 0, 0, -2208, 0, 0, 960, 0, 0, -1728, 0, 0, 480, 0, 0, 288, 0, 0, 960, 0, 0, -192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, -960, 0, 0, -288, 0, 0, -480, 0, 0, 1728, 0, 0, -960, 0, 0, 2208, 0, 0, -1440, 0, 0, 0, 0, 0, 0, -1920, 0, 0, 2688, 0, 0, -1440, 0, 0, 2208, 0, 0, 0, 0, 0, -768, 0, 0, -480, 0, 0, -288, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def output : Vec := #[0, 0, 0, 0, 0, 0, 0, 0, 0, -3840, 0, 0, 1920, 0, 0, -1920, 0, 0, 0, 0, 0, -3840, 0, 0, 5760, 0, 0, -5760, 0, 0, 7680, 0, 0, 0, 0, 0, 0, 5760, 0, 0, -3840, 0, 0, 3840, 0, 0, -1920, 0, 0, 1920, 0, 0, -3840, 0, 0, 3840, 0, 0, -5760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5760, 0, 0, -3840, 0, 0, 3840, 0, 0, -1920, 0, 0, 1920, 0, 0, -3840, 0, 0, 3840, 0, 0, -5760, 0, 0, 0, 0, 0, 0, -7680, 0, 0, 5760, 0, 0, -5760, 0, 0, 3840, 0, 0, 0, 0, 0, 1920, 0, 0, -1920, 0, 0, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def outputA : Vec := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -153600, 0, 0, -153600, 0, 0, 0, 0, 0, 0, 0, 0, 153600, 0, 0, 153600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 153600, 0, 0, 0, 0, 0, 307200, 0, 0, -153600, 0, 0, -153600, 0, 0, 0, 0, 0, -307200, 0, 0, 153600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -153600, 0, 0, 307200, 0, 0, 0, 0, 0, 153600, 0, 0, 153600, 0, 0, -307200, 0, 0, 0, 0, 0, -153600, 0, 0, 0, 0, 0, 0, 0, 0, 0, -153600, 0, 0, -153600, 0, 0, 0, 0, 0, 0, 0, 0, 153600, 0, 0, 153600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem actualTrace : tracefree=output0 := by native_decide
theorem firstTriplet : fourTriplet output0 0 4=output1 := by native_decide
theorem secondTriplet : fourTriplet output1 1 5=output := by native_decide
theorem selectedRadials : fourTriplet output 0 4=scaleV 4 output ∧
    fourTriplet output 1 5=scaleV 4 output := by native_decide
theorem outputGauss : (List.range 3).all
    (fun a=>total output a [0,1,2,3,4,5] true == scaleV 0 output)=true := by native_decide
theorem actualOutA : outA output=outputA := by native_decide
theorem actualOutSquare : outA outputA=scaleV (-1280) output := by native_decide
theorem selectedNorm : weightNormThree output=884736000 := by native_decide
/-- Integer weighted norm divided by 3*4096² is 1125/64. -/
theorem selectedNormRatio : (884736000:Nat)*64=1125*3*4096*4096 := by decide +kernel
/-- The temporary R pole 732 corresponds to Q²=183/16,
and the non-erasing output R pole 1280 to Q²=20. -/
theorem exactPoles : (732:Nat)*16=183*64 ∧ 1280=20*64 := by decide +kernel
end LQG.Kinematics.KS.QSDZeroVolumeTransition
