import Std.Tactic

/-! Exact mixed and triplet angular coefficients of the ordinary QSD-I
raising word at the nondegenerate closed tetrahedron in the companion
note. The differentiations that enter the magnetic Poisson symbol are
implemented with denominator-cleared integral coordinates. -/
namespace LQG.Kinematics.KS.QSDFullTetraAngularSymbol

structure V where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, BEq, Inhabited

def z : V := ⟨0,0,0⟩
def unit : Nat → V
  | 0 => ⟨1,0,0⟩
  | 1 => ⟨0,1,0⟩
  | _ => ⟨0,0,1⟩
def atv (u : V) : Nat → Int
  | 0 => u.x | 1 => u.y | _ => u.z
def plus (u v : V) : V := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def minus (u v : V) : V := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def times (k : Int) (u : V) : V := ⟨k*u.x,k*u.y,k*u.z⟩
def dot (u v : V) := u.x*v.x+u.y*v.y+u.z*v.z
def cross (u v : V) : V :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩

/-- Matrices are stored as three consecutive columns. -/
structure M where
  a : V
  b : V
  c : V
  deriving DecidableEq, BEq, Inhabited

def col (h : M) : Nat → V
  | 0 => h.a | 1 => h.b | _ => h.c
def timesv (h : M) (v : V) := plus (times v.x h.a) (plus (times v.y h.b) (times v.z h.c))
def transv (h : M) (v : V) : V := ⟨dot h.a v,dot h.b v,dot h.c v⟩
def cols (f : Nat→V) : M := ⟨f 0,f 1,f 2⟩

def F : M := ⟨⟨1,1,1⟩,⟨1,-1,-1⟩,⟨-1,1,-1⟩⟩
/-- 2 F^(-transpose), equal to twice the closed volume gradient. -/
def P : M := ⟨⟨1,1,0⟩,⟨1,0,-1⟩,⟨0,1,-1⟩⟩
def b4 : Nat → V
  | 0 => ⟨-1,-1,-1⟩ | 1 => ⟨3,-1,-1⟩
  | 2 => ⟨-1,3,-1⟩ | _ => ⟨-1,-1,3⟩
def d8 (i : Nat) := timesv P (b4 i)
def wedge : Nat → Nat × Nat × V
  | 0 => (0,1,⟨0,-1,1⟩) | 1 => (0,2,⟨1,0,-1⟩)
  | 2 => (0,3,⟨-1,1,0⟩) | 3 => (1,2,⟨0,0,1⟩)
  | 4 => (1,3,⟨0,-1,0⟩) | _ => (2,3,⟨1,0,0⟩)

/-- 8 times the derivative of D=(sqrt(det F)/2)F^(-transpose)
with respect to the nonsymmetric old matrix entry F_rc. -/
def Q (r c : Nat) : M := cols fun n =>
  minus (times (atv (col P c) r) (col P n))
        (times (2*atv (col P n) r) (col P c))

/-- 64 times the derivative of the four K harmonics. Here the old
Lie-Poisson vector field itself vanishes but its derivative does not. -/
def dk64 (w h r c : Nat) : Int := Id.run do
  let (i,j,ww) := wedge w
  let a := timesv P ww
  let dd := fun n => timesv (Q r c) (b4 n)
  let da := timesv (Q r c) ww
  if h==0 then
    return dot (minus (dd i) (dd j)) a + dot (minus (d8 i) (d8 j)) da
  let db := cols fun n =>
    plus (times 4 (cross (if n==c then unit r else z) (d8 (n+1))))
         (cross (col F n) (dd (n+1)))
  let v := plus (timesv P (transv db a))
    (plus (cross da (plus (d8 i) (d8 j))) (cross a (plus (dd i) (dd j))))
  return atv v (h-1)

/-- 8 times each local K gradient; divisibility is separately checked. -/
def grad8 (w h : Nat) : M := cols fun c =>
  ⟨dk64 w h 0 c / 8,dk64 w h 1 c / 8,dk64 w h 2 c / 8⟩

def det (i j k : V) := dot i (cross j k)
def mixed (a b : M) :=
  det a.a b.b P.c + det a.b b.c P.a + det a.c b.a P.b -
  det a.a b.c P.b - det a.b b.a P.c - det a.c b.b P.a

/-- 128 times the ordered two-arc tensor; 8 times each K gradient and
twice D supply the denominator. No angular masks or orbit folding. -/
def t128 (w h v k : Nat) := mixed (grad8 w h) (grad8 v k)

theorem regular_metric_duality :
    transv F P.a=times 2 (unit 0) ∧ transv F P.b=times 2 (unit 1) ∧
    transv F P.c=times 2 (unit 2) := by decide

theorem scalar_grad_reference : grad8 3 0 =
    ⟨⟨0,-2,0⟩,⟨0,0,-2⟩,⟨0,-2,-2⟩⟩ := by decide

/-- Same-wedge scalar, scalar/vector and vector/vector entries, and
a real complementary-wedge mixed entry. Values use the non-doubled
tensor normalization fixed by the -1/8 ordinary scalar witness. -/
theorem genuine_angular_witnesses :
    t128 3 0 3 0 = -16 ∧ t128 3 0 3 2 = -12 ∧
    t128 3 0 3 3 = 12 ∧ t128 3 2 3 2 = -16 ∧
    t128 0 0 5 1 = -12 := by decide

def allDkIntegral (w : Nat) := (List.range 4).all fun h =>
  (List.range 3).all fun r => (List.range 3).all fun c => dk64 w h r c % 8 == 0

set_option maxRecDepth 2400 in
theorem no_angular_rounding :
    (List.range 6).all allDkIntegral = true := by decide

end LQG.Kinematics.KS.QSDFullTetraAngularSymbol
