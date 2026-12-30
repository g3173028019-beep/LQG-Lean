import Std
/-! A colored ball for the intrinsic Han–Pan cosmological spin foam.
    This file checks the finite graph, spacelike facets and actual face-area
    rank. The curved-geometric and Chern–Simons reconstruction steps are
    stated separately in the accompanying note. -/
namespace LQG.Continuum.IntrinsicLambdaColoredBall

structure V where
  t : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def sm (k : Int) (v : V) : V := ⟨k*v.t,k*v.x,k*v.y,k*v.z⟩
def add (a b : V) : V := ⟨a.t+b.t,a.x+b.x,a.y+b.y,a.z+b.z⟩
def sub (a b : V) : V := add a (sm (-1) b)
def eta (a : V) : V := ⟨-a.t,a.x,a.y,a.z⟩
def ip (a b : V) : Int := -a.t*b.t+a.x*b.x+a.y*b.y+a.z*b.z

def old : Nat → V
  | 0 => ⟨0,4,4,4⟩
  | 1 => ⟨0,4,-4,-4⟩
  | 2 => ⟨0,-4,4,-4⟩
  | 3 => ⟨0,-4,-4,4⟩
  | _ => ⟨1,0,0,0⟩

def s : Int := 4681
def d : Int := 9362
def w : V := ⟨1,18144,14560,14112⟩

theorem weighted_center :
  w = add (sm 4096 (old 0)) (add (sm 512 (old 1))
    (add (sm 64 (old 2)) (add (sm 8 (old 3)) (old 4)))) := by decide +kernel

def outer (i : Nat) := sm (d*s) (old i)
def inner (i : Nat) := sub (sm (d+1) w) (sm s (old i))

def bit (m i : Nat) := (m / 2^i) % 2
def vertex (m i : Nat) := if bit m i = 0 then outer i else inner i
def colors := List.range 5
def words := List.range 32
def weight (m : Nat) := (colors.map (bit m)).sum
def flip (m i : Nat) := if bit m i = 0 then m+2^i else m-2^i
def remaining (i : Nat) := colors.filter (fun j => j != i)
def parityCheck (m : Nat) := colors.all (fun i =>
  (flip m i < 32) && (flip (flip m i) i == m) &&
  (weight (flip m i) % 2 != weight m % 2))

theorem colored_face_identifications :
  words.all parityCheck = true := by decide +kernel

theorem punctured_dual :
  (words.filter (fun m => m != 0)).length = 31 ∧
  (words.filter (fun m => m != 0 && weight m % 2 == 0)).length = 15 ∧
  (words.filter (fun m => weight m % 2 == 1)).length = 16 ∧
  (words.filter (fun m => weight m == 1)).length = 5 := by decide +kernel

theorem internal_face_counts :
  10*2^2-10=30 ∧ 10*2^3-10=70 ∧ 5*2^4-5=75 ∧
  31*5=2*75+5 ∧ 31*10=4*70+3*10 := by decide +kernel

def det3 (a b c d' e f g h i : Int) :=
  a*(e*i-f*h)-b*(d'*i-f*g)+c*(d'*h-e*g)

def xyz (a b c : V) := det3 a.x a.y a.z b.x b.y b.z c.x c.y c.z
def tyz (a b c : V) := det3 a.t a.y a.z b.t b.y b.z c.t c.y c.z
def txz (a b c : V) := det3 a.t a.x a.z b.t b.x b.z c.t c.x c.z
def txy (a b c : V) := det3 a.t a.x a.y b.t b.x b.y c.t c.x c.y

def cone (p q r v : V) : Bool :=
  let a := sub q p
  let b := sub r p
  let c := sub v p
  let e := (xyz a b c)^2
  decide (5*(e-(tyz a b c)^2-(txz a b c)^2-(txy a b c)^2)>2*e)

def coneBy (m : Nat) : List Nat → Bool
  | [a,b,c,i] => cone (vertex m a) (vertex m b) (vertex m c) (vertex m i)
  | _ => false

def checkHole (i : Nat) :=
  (words.filter (fun m => bit m i == 0)).all (fun m => coneBy m (remaining i))

set_option maxHeartbeats 5000000 in
theorem all_eighty_tetrahedra_have_strict_spacelike_margin :
  checkHole 0 = true ∧ checkHole 1 = true ∧ checkHole 2 = true ∧
  checkHole 3 = true ∧ checkHole 4 = true := by decide +kernel

def det4 (a b c e : V) : Int :=
  a.t*xyz b c e-a.x*tyz b c e+a.y*txz b c e-a.z*txy b c e

/-- Half the derivative of the squared parallelogram area to the original
edge j--k, rescaled by the common positive coordinate denominator. -/
def areaCovector (i j k : Nat) : V :=
  let e := sub (old k) (old j)
  let z := sub (inner i) (outer j)
  sub (sm (ip e e) (eta z)) (sm (ip e z) (eta e))

def spinMinor (i : Nat) : Int :=
  match remaining i with
  | [a,b,c,e] => det4 (areaCovector i a b) (areaCovector i a c)
    (areaCovector i a e) (areaCovector i b c)
  | _ => 0

theorem five_true_blocks :
  spinMinor 0 % 1009 = 732 ∧ spinMinor 1 % 1009 = 663 ∧
  spinMinor 2 % 1009 = 913 ∧ spinMinor 3 % 1009 = 267 ∧
  spinMinor 4 % 1009 = 798 := by decide +kernel

theorem five_blocks_nonsingular :
  spinMinor 0 ≠ 0 ∧ spinMinor 1 ≠ 0 ∧ spinMinor 2 ≠ 0 ∧
  spinMinor 3 ≠ 0 ∧ spinMinor 4 ≠ 0 := by decide +kernel

#print axioms all_eighty_tetrahedra_have_strict_spacelike_margin
#print axioms five_blocks_nonsingular
end LQG.Continuum.IntrinsicLambdaColoredBall
