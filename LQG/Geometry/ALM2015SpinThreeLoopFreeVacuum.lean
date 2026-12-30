import Lean
/-! Exact old magnetic and transcendental-interval witnesses, in source
Q=4q normalization, for the no-special-loop spin-three ALM root.
Everything here is integer-kernel arithmetic; no floating-point oracle,
native_decide, sorry, or axiom supplies an evaluator. -/
namespace LQG.Geometry.ALM2015SpinThreeLoopFreeVacuum

structure V where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def wdot (v u : V) : Int := v.a*u.a+5*v.b*u.b+9*v.c*u.c+13*v.d*u.d
def scale (n : Int) (u : V) : V := ⟨n*u.a,n*u.b,n*u.c,n*u.d⟩
def add (u v : V) : V := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩

/-- 77 times the Q² matrix from the spin-three even magnetic basis
rescaled by sqrt(2h+1), h=0,2,4,6. -/
def P77 (u : V) : V :=
  ⟨59136*u.a-221760*u.b,
   -44352*u.a+451440*u.b-418176*u.c,
   -232320*u.b+620736*u.c-218400*u.d,
   -151200*u.c+117936*u.d⟩

def z : V := ⟨2145,572,390,500⟩
def l : V := ⟨66,0,-7,-18⟩
def m : V := ⟨12,-13,-6,5⟩
def u : V := ⟨12,-45,46,-9⟩

theorem trueP2Spectrum : P77 z=scale 0 z ∧
    P77 l=scale (77*768) l ∧ P77 m=scale (77*3888) m ∧
    P77 u=scale (77*11568) u ∧
    wdot z l=0 ∧ wdot z m=0 ∧ wdot z u=0 ∧
    wdot l m=0 ∧ wdot l u=0 ∧ wdot m u=0 ∧
    wdot l l=9009 ∧ wdot m m=1638 ∧ wdot u u=30366 := by decide

/-- (9,2,2,2)/7 is the symmetric sum of three old pair singlets. -/
theorem symVector : scale 7 (add z (scale 2 u))=scale 1687 ⟨9,2,2,2⟩ := by decide

/-- Magnetic weights on the totally symmetric fourth power of spin
3: number of nondecreasing 4-tuples of weights −3,..,3 summing to
0 or 1; the difference is exactly the spin-zero multiplicity. -/
def symCount (s : Nat) : Nat :=
  (List.range 7).foldl (fun n i => n+(List.range 7).foldl
    (fun a j => a+(List.range 7).foldl (fun b k => b+
      ((List.range 7).filter (fun t => i≤j && j≤k && k≤t && i+j+k+t=s+12)).length) 0) 0) 0

theorem exactSymMultiplicity : symCount 0=18 ∧ symCount 1=16 := by decide

def D : Int := 1000
def sin9 (x : Int) : Int :=
   362880*x*D^8-60480*x^3*D^6+3024*x^5*D^4-72*x^7*D^2+x^9
def sin7 (x : Int) : Int := sin9 x-x^9
def cos12 (x : Int) : Int :=
   479001600*D^12-239500800*x^2*D^10+19958400*x^4*D^8-
   665280*x^6*D^6+11880*x^8*D^4-132*x^10*D^2+x^12
def cos10 (x : Int) : Int := cos12 x-x^12

/-- Alternating Taylor bounds for actual angles: since all arguments
are positive and ≤1.571, these signs enclose pi/2, asin(3/4),
asin(1/6) in the stated milliradian bins. -/
theorem exactTrigBrackets :
    0<cos10 1570 ∧ cos12 1571<0 ∧
    4*sin9 848<3*362880*D^9 ∧ 3*362880*D^9<4*sin7 849 ∧
    6*sin9 167<362880*D^9 ∧ 362880*D^9<6*sin7 168 := by decide

def sqrtBracket (t n : Int) : Prop := 0≤t ∧ t^2≤n*D^2 ∧ n*D^2<(t+1)^2
def inv8Bracket (t n : Int) : Prop := 0<t ∧ n*t^8≤D^8 ∧ D^8<n*(t+1)^8

theorem radicalBounds : sqrtBracket 3464 12 ∧ sqrtBracket 8485 72 ∧
    sqrtBracket 11916 142 ∧ sqrtBracket 7348 54 ∧
    inv8Bracket 435 768 ∧ inv8Bracket 355 3888 ∧
    inv8Bracket 310 11568 := by
  unfold sqrtBracket inv8Bracket D
  decide

structure Ival where
  lo : Int
  hi : Int
deriving DecidableEq

def iv (x : Int) : Ival := ⟨x,x⟩
def bin (x : Int) : Ival := ⟨x,x+1⟩
def plus (x y : Ival) : Ival := ⟨x.lo+y.lo,x.hi+y.hi⟩
def times (x y : Ival) : Ival :=
  let a:=x.lo*y.lo
  let b:=x.lo*y.hi
  let c:=x.hi*y.lo
  let d:=x.hi*y.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩

def innerBox (x y : V) (a b c d : Ival) : Ival :=
  plus (plus (times (iv (x.a*y.a)) a) (times (iv (5*x.b*y.b)) b))
       (plus (times (iv (9*x.c*y.c)) c) (times (iv (13*x.d*y.d)) d))

def angleRow (v s : V) (full : Bool) : Ival :=
  let c := if full then times (iv 3) (bin 1570) else iv 0
  innerBox v s (plus c (bin 1570)) (plus c (bin 848))
               (plus c (bin 167)) (plus c ⟨-849,-848⟩)

def term (v s : V) (b : Int) (full : Bool) : Ival :=
  times (bin b) (times
    (innerBox u v (bin 3464) (bin 8485) (bin 11916) (bin 7348))
    (angleRow v s full))

/-- All rows have common denominator D³ times the product of the
three positive Gram norms. The overall 12*b_11568 and gravitational
constants are omitted only because they are the same, nonzero
factor for BOTH tested columns. -/
def qden : Int := D^3*9009*1638*30366
def allTerms (s : V) (full : Bool) : Ival := plus
  (times (iv (1638*30366)) (term l s 435 full))
  (plus (times (iv (9009*30366)) (term m s 355 full))
        (times (iv (9009*1638)) (term u s 310 full)))

theorem strictMatrixIntervals :
    -185000*qden<(allTerms z false).lo ∧ (allTerms z false).hi< -181000*qden ∧
     500000*qden<(allTerms u true).lo ∧ (allTerms u true).hi<504000*qden := by decide

/-- The finite normalized root vacuum has positive-volume
probability p = K_z²||u||² /(K_z²||u||²+K_u²||z||²).
Both spectral inequalities are conservative, exact and strict. -/
theorem positiveVolumeProbabilityBounds :
    3000*(181000^2)*wdot u u >
       (181000^2)*wdot u u+(504000^2)*wdot z z ∧
    2500*(185000^2)*wdot u u <
       (185000^2)*wdot u u+(500000^2)*wdot z z := by decide

#print axioms trueP2Spectrum
#print axioms symVector
#print axioms exactSymMultiplicity
#print axioms exactTrigBrackets
#print axioms radicalBounds
#print axioms strictMatrixIntervals
#print axioms positiveVolumeProbabilityBounds
end LQG.Geometry.ALM2015SpinThreeLoopFreeVacuum
