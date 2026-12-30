import Std
import LQG.Continuum.IntrinsicLambdaColoredBall

/-! The genuinely finite h=1/32, Lambda=1 Nariai sample. All local
proper-curved-simplex signatures and both incompatible boundary products
are checked with outward integers. Taylor remainder estimates are analytic. -/
namespace LQG.Continuum.IntrinsicLambdaNariaiFiniteInterval
open LQG.Continuum.IntrinsicLambdaColoredBall

structure Box where
  lo : Int
  hi : Int
  good : Bool
  deriving Inhabited

def scale : Int := 10^26
def ceilDiv (n d : Int) := - ((-n)/d)
def point (n d : Int) : Box := ⟨n*scale/d, ceilDiv (n*scale) d, decide (d>0)⟩
def plus (x y : Box) : Box := ⟨x.lo+y.lo,x.hi+y.hi,x.good && y.good⟩
def neg (x : Box) : Box := ⟨-x.hi,-x.lo,x.good⟩
def minus (x y : Box) := plus x (neg y)
def times (x y : Box) : Box :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨(min (min a b) (min c d))/scale, ceilDiv (max (max a b) (max c d)) scale,
    x.good && y.good⟩
def wide (x : Box) (k : Int) : Box := ⟨x.lo-k,x.hi+k,x.good⟩
def guardMag (x : Box) (d : Int) : Box :=
  ⟨x.lo,x.hi,x.good && decide (-scale ≤ d*x.lo ∧ d*x.hi ≤ scale)⟩
def poly (q : Box) (ds : List Int) : Box :=
  ds.foldr (fun d y => plus (times y q) (point 1 d)) (point 0 1)
def trig (q : Box) (sinc : Bool) : Box :=
  let a := neg (guardMag q 200)
  let ds : List Int := if sinc then [1,6,120,5040,362880,39916800,6227020800]
                       else [1,2,24,720,40320,3628800,479001600]
  wide (poly a ds) 100
def inverseSq (c : Box) : Box :=
  let v := guardMag (times (point 2 1) (minus (point 1 1) c)) 100
  wide (times v (poly v [1,12,90,560,3150,16632,84084,411840,1969110,9237800])) 30000

def origin : V := ⟨0,0,0,0⟩
def tangent : Nat → V
  | 0 => ⟨0,64,0,0⟩
  | 1 => ⟨0,0,64,0⟩
  | 2 => ⟨0,0,0,64⟩
  | _ => ⟨1,8,16,32⟩
def part (sphere : Bool) (v w : V) : Box :=
  point (if sphere then v.y*w.y+v.z*w.z else v.x*w.x-v.t*w.t) (2048^2)
def separation (sphere : Bool) (v w : V) : Box :=
  let a := part sphere v v
  let b := part sphere w w
  let j := part sphere v w
  inverseSq (plus (times (trig a false) (trig b false))
    (times (times j (trig a true)) (trig b true)))
def outerC (v w : V) : Box :=
  trig (times (plus (separation false v w) (separation true v w)) (point 1 3)) false

def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def computeRod (r : Nat) : Box :=
  if r<4 then outerC origin (tangent r) else
    let p := pairs[(r-4)/2]!
    let v := tangent p.2
    outerC (tangent p.1) (if r%2=0 then v else sm (-1) v)

def grid : List Int :=
  [999837243998444298,999837243998444298,999837243998444298,999946634449364854,
   999674496826918899,999674496826918899,999674496826918899,999674496826918899,
   999824568778867828,999743194433210754,999674549809975054,999674549809975054,
   999865270037592972,999702521347277045,999946637760526892,999621140378313849]
def fastRod (r : Nat) : Box :=
  let c := grid[r]!
  ⟨(c-1)*10^8,(c+2)*10^8,true⟩
def contained (r : Nat) : Bool :=
  let a := computeRod r
  let b := fastRod r
  a.good && decide (b.lo ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ b.hi)
set_option maxHeartbeats 3000000 in
theorem actual_finite_rods_verified :
  (List.range 16).all contained = true := by decide +kernel

def gram (i j : Nat) : Box :=
  if i=j then point 1 1 else
    let a := min i j
    let b := max i j
    if a=0 then fastRod ((b-1)/2) else
      let u := (a-1)/2
      let v := (b-1)/2
      let ix := if u=0 then v-1 else if u=1 then v+1 else 5
      fastRod (4+2*ix+(a+b)%2)
def mean (i j : Nat) : Box :=
  times (point 1 2) (plus (gram (1+2*i) (1+2*j)) (gram (1+2*i) (2+2*j)))
def discriminant (second : Bool) : Box :=
  minus (times (mean 0 1) (mean 2 3))
    (if second then times (mean 0 3) (mean 1 2) else times (mean 0 2) (mean 1 3))
theorem incompatible_at_finite_mesh :
  let d := discriminant false
  let e := discriminant true
  (-7*scale < 10^9*d.lo ∧ 10^9*d.hi < -6*scale ∧
  -46*scale < 10^9*e.lo ∧ 10^9*e.hi < -45*scale) := by decide +kernel

def two (a b c d : Box) := minus (times a d) (times b c)
def dThree (m : Nat → Nat → Box) : Box :=
  plus (minus (times (m 0 0) (two (m 1 1) (m 1 2) (m 2 1) (m 2 2)))
              (times (m 0 1) (two (m 1 0) (m 1 2) (m 2 0) (m 2 2))))
       (times (m 0 2) (two (m 1 0) (m 1 1) (m 2 0) (m 2 1)))
def dFour (m : Nat → Nat → Box) : Box :=
  let c := fun (k : Nat) => times (m 0 k) (dThree (fun i j => m (i+1) (if j<k then j else j+1)))
  plus (minus (c 0) (c 1)) (minus (c 2) (c 3))

def facePass (s : List Nat) : Bool :=
  let p := s[0]!
  let g := fun (a b : Nat) =>
    let i := s[a+1]!
    let j := s[b+1]!
    minus (gram i j) (times (gram p i) (gram p j))
  match s.length with
  | 2 => decide (10^4*(g 0 0).lo > scale)
  | 3 => decide (10^9*(two (g 0 0) (g 0 1) (g 1 0) (g 1 1)).lo > 8*scale)
  | 4 => decide (10^13*(dThree g).lo > 5*scale)
  | 5 => decide (10^18*(dFour g).hi < -2*scale)
  | _ => true
def cell (k : Nat) : List Nat := 0 :: (List.range 4).map (fun i => 1+2*i+k/2^i%2)
def select (s : List Nat) (k : Nat) : List Nat :=
  ((List.range s.length).filter (fun i => k/2^i%2 == 1)).map (fun i => s[i]!)
def cellPass (k : Nat) : Bool :=
  ((List.range 32).filter (fun m => decide (2 ≤ (select (cell k) m).length))).all
    (fun m => facePass (select (cell k) m))
set_option maxHeartbeats 3500000 in
theorem every_finite_simplex_and_facet_admissible :
  (List.range 16).all cellPass = true := by decide +kernel

#print axioms actual_finite_rods_verified
#print axioms incompatible_at_finite_mesh
#print axioms every_finite_simplex_and_facet_admissible
end LQG.Continuum.IntrinsicLambdaNariaiFiniteInterval
