import LQG.Geometry.ALMActualSingleClockRefinementRepair

/-! Exact rational interval certificate for a real positive
multi-ray scalar-clock second-macro-Gram-jet repair.
The original angular force expansion and Banach fixed-point
argument are supplied in the accompanying analytic note. -/
namespace LQG.Geometry.ALMActualScalarSecondMacroRefinement
open Lean.Grind

structure I where
  lo : Rat
  hi : Rat
  deriving Repr

def pt (x : Rat) : I := ⟨x,x⟩
def iadd (x y : I) : I := ⟨x.lo+y.lo,x.hi+y.hi⟩
def ineg (x : I) : I := ⟨-x.hi,-x.lo⟩
def imul (x y : I) : I :=
  let a:=x.lo*y.lo
  let b:=x.lo*y.hi
  let c:=x.hi*y.lo
  let d:=x.hi*y.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
instance : Add I := ⟨iadd⟩
instance : Neg I := ⟨ineg⟩
instance : Sub I := ⟨fun a b => a+(-b)⟩
instance : Mul I := ⟨imul⟩
def ipow (a : I) : Nat → I
  | 0 => pt 1
  | n+1 => a*ipow a n
instance : HPow I Nat I := ⟨ipow⟩

def S2 : I := ⟨14142135623730950488016887242096 / 10^31,
               14142135623730950488016887242097 / 10^31⟩
def S3 : I := ⟨17320508075688772935274463415058 / 10^31,
               17320508075688772935274463415059 / 10^31⟩
def Pi : I := ⟨31415926535897932384626433832795 / 10^31,
               31415926535897932384626433832796 / 10^31⟩

def atanPartial (z : Rat) (n : Nat) : Rat :=
  (List.range n).foldl (fun (a : Rat) (j : Nat) => a+(-1:Rat)^j*z^(2*j+1)/((2*j+1:Nat):Rat)) 0

def atanUpper (z : Rat) : Rat := atanPartial z 30+z^61/61

theorem constantIntervals :
    S2.lo*S2.lo<2 ∧ 2<S2.hi*S2.hi ∧
    S3.lo*S3.lo<3 ∧ 3<S3.hi*S3.hi ∧
    Pi.lo < 16*atanPartial (1/5) 30-4*atanUpper (1/239) ∧
    16*atanUpper (1/5)-4*atanPartial (1/239) 30 < Pi.hi := by
  native_decide

structure Term where
  c : I
  d : Nat
  r : Nat
  x : Nat

def evalTerm (z : List I) (t : Term) : I :=
  t.c*z.getD 0 (pt 0)^t.d*z.getD 1 (pt 0)^t.r*z.getD 2 (pt 0)^t.x

def eval (z : List I) (p : List Term) : I :=
  p.foldl (fun a t => a+evalTerm z t) (pt 0)

def diffTerm (k : Nat) (t : Term) : Term :=
  match k with
  | 0 => ⟨t.c*pt (t.d:Rat), t.d-1,t.r,t.x⟩
  | 1 => ⟨t.c*pt (t.r:Rat), t.d,t.r-1,t.x⟩
  | _ => ⟨t.c*pt (t.x:Rat), t.d,t.r,t.x-1⟩
def diff (k : Nat) (p : List Term) : List Term := p.map (diffTerm k)

def F0 : List Term := [
  ⟨((pt ((9680:Rat)/15979))*S2),1,4,0⟩,
  ⟨(pt ((9680:Rat)/15979)),1,2,1⟩,
  ⟨((pt ((-1:Rat)/100))*((pt (662:Rat))+((pt (495:Rat))*S2))),1,2,0⟩,
  ⟨((pt ((-4000:Rat)/15979))*S2),0,4,1⟩,
  ⟨((pt ((22395:Rat)/15979))*S2),0,4,0⟩,
  ⟨(pt ((-4000:Rat)/15979)),0,2,2⟩,
  ⟨(pt ((22395:Rat)/15979)),0,2,1⟩,
  ⟨((pt ((-1:Rat)/4000))*((pt (34395:Rat))+((pt (19979:Rat))*S3)+((pt (20328:Rat))*S2))),0,2,0⟩,
  ⟨((pt ((15979:Rat)/4000))*S2),0,0,1⟩,
]

def F1 : List Term := [
  ⟨((pt ((9680:Rat)/15979))*Pi*((pt (18:Rat))+((pt (-3:Rat))*(S2*S3))+((pt (8:Rat))*S3)+((pt (27:Rat))*S2))),1,4,0⟩,
  ⟨((pt ((174240:Rat)/15979))*Pi*((pt (3:Rat))+S2)),1,2,1⟩,
  ⟨((pt ((-1:Rat)/100))*((pt (8712:Rat))+((pt (31590:Rat))*Pi)+((pt (-2211:Rat))*Pi*(S2*S3))+((pt (5896:Rat))*Pi*S3)+((pt (20925:Rat))*Pi*S2))),1,2,0⟩,
  ⟨((pt ((-4000:Rat)/15979))*Pi*((pt (18:Rat))+((pt (-3:Rat))*(S2*S3))+((pt (8:Rat))*S3)+((pt (27:Rat))*S2))),0,4,1⟩,
  ⟨((pt ((3:Rat)/15979))*Pi*((pt (198286:Rat))+((pt (-22395:Rat))*(S2*S3))+((pt (59720:Rat))*S3)+((pt (201555:Rat))*S2))),0,4,0⟩,
  ⟨((pt ((-36:Rat)/15979))*Pi*((pt (21979:Rat))+((pt (2000:Rat))*S2))),0,2,2⟩,
  ⟨((pt ((3:Rat)/15979000))*Pi*((pt (403110000:Rat))+((pt (134370000:Rat))*S2)+((pt (255328441:Rat))*S3))),0,2,1⟩,
  ⟨((pt ((-9:Rat)/800000))*((pt (27516000:Rat))+((pt (10084555:Rat))*Pi)+((pt (-1248200:Rat))*Pi*(S2*S3))+((pt (15388400:Rat))*Pi*S2)+((pt (16864647:Rat))*Pi*S3))),0,2,0⟩,
  ⟨((pt (18:Rat))*Pi),0,0,2⟩,
  ⟨((pt ((15979:Rat)/4000))*Pi*((pt (18:Rat))+((pt (-4:Rat))*S3)+((pt (-3:Rat))*(S2*S3))+((pt (27:Rat))*S2))),0,0,1⟩,
  ⟨((pt ((765985323:Rat)/4000000))*Pi),0,0,0⟩,
]

def F2 : List Term := [
  ⟨((pt ((-19360:Rat)/15979))*Pi*((pt (9:Rat))+((pt (7:Rat))*S3))),1,4,0⟩,
  ⟨((pt ((-522720:Rat)/15979))*Pi),1,2,1⟩,
  ⟨((pt ((1:Rat)/50))*((pt (4356:Rat))+((pt (15795:Rat))*Pi)+((pt (5159:Rat))*Pi*S3))),1,2,0⟩,
  ⟨((pt ((8000:Rat)/15979))*Pi*((pt (9:Rat))+((pt (7:Rat))*S3))),0,4,1⟩,
  ⟨((pt ((-42:Rat)/15979))*Pi*((pt (467:Rat))+((pt (7465:Rat))*S3))),0,4,0⟩,
  ⟨((pt ((216000:Rat)/15979))*Pi),0,2,2⟩,
  ⟨((pt ((-3:Rat)/15979000))*Pi*((pt (403110000:Rat))+((pt (255328441:Rat))*S3))),0,2,1⟩,
  ⟨((pt ((9:Rat)/800000))*((pt (27516000:Rat))+((pt (12093760:Rat))*Pi)+((pt (31966400:Rat))*S3)+((pt (27352647:Rat))*Pi*S3))),0,2,0⟩,
  ⟨((pt (-18:Rat))*Pi),0,0,2⟩,
  ⟨((pt ((-15979:Rat)/2000))*Pi*((pt (9:Rat))+S3)),0,0,1⟩,
  ⟨((pt ((-765985323:Rat)/4000000))*Pi),0,0,0⟩,
]

def F : List (List Term) := [F0,F1,F2]
def center : List Rat := [((1383852403:Rat)/100000000),((366320231:Rat)/100000000),((193574559:Rat)/25000000)]
def radius : Rat := ((1:Rat)/100000)
def inverseMid : List (List I) := [
  [pt ((-65683791977:Rat)/1000000000000),pt ((28441229:Rat)/100000000000),pt ((-295399191:Rat)/1000000000000)],
  [pt ((1600213641:Rat)/500000000000),pt ((-9082673:Rat)/1000000000000),pt ((11362337:Rat)/1000000000000)],
  [pt ((-1802492151:Rat)/250000000000),pt ((-1229081:Rat)/250000000000),pt ((-3681963:Rat)/40000000000)],
]

def box : List I := center.map (fun z=>⟨z-radius,z+radius⟩)
def residual : List I := F.map (eval (center.map pt))
def deriv : List (List I) :=
  F.map (fun p => (List.range 3).map (fun j => eval box (diff j p)))

def dot (a b : List I) : I :=
  (List.zipWith (·*·) a b).foldl (·+·) (pt 0)
def col (m : List (List I)) (j : Nat) : List I :=
  m.map (fun row => row.getD j (pt 0))
def correction : List I := inverseMid.map (fun row=>dot row residual)
def contraction : List (List I) :=
  (List.range 3).map (fun i =>
    (List.range 3).map (fun j =>
      pt (if i=j then 1 else 0)-dot (inverseMid.getD i []) (col deriv j)))
def upperAbs (i : I) : Rat := max (-i.lo) i.hi
def maxAbs (xs : List I) : Rat :=
  xs.foldl (fun a i=>max a (upperAbs i)) 0
def maxRowSum (m : List (List I)) : Rat :=
  m.foldl (fun a row=>max a (row.foldl (fun b i=>b+upperAbs i) 0)) 0

theorem exactContractionCertificate :
    maxAbs correction < 1/100000000 ∧
    maxRowSum contraction < 1/100 := by
  native_decide

theorem contractionMapsBox :
    (1/100000000:Rat)+(1/100)*radius<radius := by
  unfold radius
  grind

end LQG.Geometry.ALMActualScalarSecondMacroRefinement
