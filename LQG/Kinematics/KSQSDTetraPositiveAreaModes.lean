import LQG.Kinematics.KSQSDTetraAreaOrbit

/-! Independent all-positive trace and shear inputs on the one old
tetrahedron. Two-length sums are exact contractions of every grade of
the normalizable trace-monoid vector, not angular projections. -/
namespace LQG.Kinematics.KS.QSDTetraPositiveAreaModes
open LQG.Kinematics.KS.QSDOneStarPositiveSpectralWitness
open LQG.Kinematics.KS.QSDTetraAreaOrbit
open Lean.Grind
set_option maxRecDepth 6000
def zTr : Array Int := #[0,-101,35,0,0,35,0,101,0,0,-101,-35,0,0,101,-35,0,-35,0,101,0,101,35,0]
def gTr : Array Int := #[0,-64,-64,0,0,-64,0,64,0,0,-64,64,0,0,64,64,0,64,0,64,0,64,-64,0]
def hTr : Array (Array Int) := #[
  #[0,12,12,0,0,2,6,8,0,6,2,8,0,-6,-2,8,0,-2,-6,8,0,-16,16,0],
  #[12,-24,0,0,2,0,-4,-10,-8,-2,10,0,-8,2,-10,0,2,0,4,-10,16,32,0,0],
  #[12,0,24,0,-8,-10,2,0,2,4,0,10,2,-4,0,10,-8,10,-2,0,16,0,32,0],
  #[0,0,0,0,-6,-4,0,-2,-6,0,4,2,6,0,4,-2,6,-4,0,2,0,0,0,0],
  #[0,2,-8,-6,0,12,0,-12,0,6,-8,-2,0,6,8,-2,0,-16,0,-16,0,-2,-8,6],
  #[2,0,-10,-4,12,24,0,0,-8,2,0,10,-8,2,0,10,16,-32,0,0,2,0,-10,4],
  #[6,-4,2,0,0,0,0,0,6,0,-2,-4,-6,0,-2,4,0,0,0,0,-6,-4,-2,0],
  #[8,-10,0,-2,-12,0,0,-24,-2,4,-10,0,-2,4,10,0,-16,0,0,-32,8,10,0,2],
  #[0,-8,2,-6,0,-8,6,-2,0,0,12,-12,0,0,-16,-16,0,8,6,-2,0,8,2,-6],
  #[6,-2,4,0,6,2,0,4,0,0,0,0,0,0,0,0,-6,2,0,-4,-6,-2,-4,0],
  #[2,10,0,4,-8,0,-2,-10,12,0,-24,0,16,0,32,0,-8,0,-2,-10,2,-10,0,4],
  #[8,0,10,2,-2,10,-4,0,-12,0,0,24,-16,0,0,32,-2,-10,-4,0,8,0,10,2],
  #[0,-8,2,6,0,-8,-6,-2,0,0,16,-16,0,0,-12,-12,0,8,-6,-2,0,8,2,6],
  #[-6,2,-4,0,6,2,0,4,0,0,0,0,0,0,0,0,-6,2,0,-4,6,2,4,0],
  #[-2,-10,0,4,8,0,-2,10,-16,0,32,0,-12,0,-24,0,8,0,-2,10,-2,10,0,4],
  #[8,0,10,-2,-2,10,4,0,-16,0,0,32,-12,0,0,24,-2,-10,4,0,8,0,10,-2],
  #[0,2,-8,6,0,16,0,-16,0,-6,-8,-2,0,-6,8,-2,0,-12,0,-12,0,-2,-8,-6],
  #[-2,0,10,-4,-16,-32,0,0,8,2,0,-10,8,2,0,-10,-12,24,0,0,-2,0,10,4],
  #[-6,4,-2,0,0,0,0,0,6,0,-2,-4,-6,0,-2,4,0,0,0,0,6,4,2,0],
  #[8,-10,0,2,-16,0,0,-32,-2,-4,-10,0,-2,-4,10,0,-12,0,0,-24,8,10,0,-2],
  #[0,16,16,0,0,2,-6,8,0,-6,2,8,0,6,-2,8,0,-2,6,8,0,-12,12,0],
  #[-16,32,0,0,-2,0,-4,10,8,-2,-10,0,8,2,10,0,-2,0,4,10,-12,-24,0,0],
  #[16,0,32,0,-8,-10,-2,0,2,-4,0,10,2,4,0,10,-8,10,2,0,12,0,24,0],
  #[0,0,0,0,6,4,0,2,-6,0,4,2,6,0,4,-2,-6,4,0,-2,0,0,0,0]
]
def zSh : Array Int := #[0,-23,23,-28,0,20,14,35,0,14,-35,-20,0,14,20,-35,0,-35,14,20,0,30,30,0]
def gSh : Array Int := #[0,0,0,-128,0,-32,64,32,0,64,-32,32,0,64,-32,-32,0,-32,64,-32,0,0,0,0]
def hSh : Array (Array Int) := #[
  #[0,0,0,24,-10,-10,-8,-2,10,-8,-10,-2,-10,-8,-10,2,10,-10,-8,2,0,0,0,0],
  #[0,0,0,12,14,4,-9,5,0,-14,19,-15,0,-14,19,15,-14,4,-9,-5,0,0,0,0],
  #[0,0,0,-12,0,-19,14,15,14,9,-4,-5,-14,9,-4,5,0,-19,14,-15,0,0,0,0],
  #[24,12,-12,0,-2,-5,-1,-14,-2,1,5,14,-2,-1,-5,14,-2,5,1,-14,8,8,8,0],
  #[-10,14,0,-2,0,6,-12,-6,0,0,-2,-2,20,10,2,-24,0,20,-4,20,-10,-12,-4,8],
  #[-10,4,-19,-5,6,12,6,0,-2,10,0,8,2,0,-30,-24,20,0,-4,28,-12,-4,-13,-3],
  #[-8,-9,14,-1,-12,6,0,6,0,0,-10,-6,10,2,0,4,-4,4,0,-4,2,-1,4,-1],
  #[-2,5,15,-14,-6,0,6,-12,-2,6,-8,0,24,-4,24,-8,-20,28,-4,0,2,-11,15,-4],
  #[10,0,14,-2,0,-2,0,-2,0,-12,6,-6,0,-4,20,20,-20,2,10,-24,10,4,12,-8],
  #[-8,-14,9,1,0,10,0,6,-12,0,-6,-6,-4,0,-4,4,10,0,-2,-4,2,4,-1,-1],
  #[-10,19,-4,5,-2,0,-10,-8,6,-6,-12,0,20,4,0,-28,2,30,0,24,-12,-13,-4,-3],
  #[-2,-15,-5,14,-2,8,-6,0,-6,-6,0,12,-20,4,-28,0,24,-24,4,8,2,15,-11,-4],
  #[-10,0,-14,-2,20,2,10,24,0,-4,20,-20,0,-12,6,6,0,-2,0,2,-10,-4,-12,-8],
  #[-8,-14,9,-1,10,0,2,-4,-4,0,4,4,-12,0,6,-6,0,-10,0,6,2,4,-1,1],
  #[-10,19,-4,-5,2,-30,0,24,20,-4,0,-28,6,6,12,0,-2,0,10,-8,-12,-13,-4,3],
  #[2,15,5,14,-24,-24,4,-8,20,4,-28,0,6,-6,0,-12,2,8,-6,0,-2,-15,11,-4],
  #[10,-14,0,-2,0,20,-4,-20,-20,10,2,24,0,0,-2,2,0,6,-12,6,10,12,4,8],
  #[-10,4,-19,5,20,0,4,28,2,0,30,-24,-2,-10,0,8,6,-12,-6,0,-12,-4,-13,3],
  #[-8,-9,14,1,-4,-4,0,-4,10,-2,0,4,0,0,10,-6,-12,-6,0,6,2,-1,4,1],
  #[2,-5,-15,-14,20,28,-4,0,-24,-4,24,8,2,6,-8,0,6,0,6,12,-2,11,-15,-4],
  #[0,0,0,8,-10,-12,2,2,10,2,-12,2,-10,2,-12,-2,10,-12,2,-2,0,0,0,0],
  #[0,0,0,8,-12,-4,-1,-11,4,4,-13,15,-4,4,-13,-15,12,-4,-1,11,0,0,0,0],
  #[0,0,0,8,-4,-13,4,15,12,-1,-4,-11,-12,-1,-4,11,4,-13,4,-15,0,0,0,0],
  #[0,0,0,0,8,-3,-1,-4,-8,-1,-3,-4,-8,1,3,-4,8,3,1,-4,0,0,0,0]
]

def ac (sh : Bool) (a b : Nat) : Int :=
  if sh then agen 0 a b - agen 1 a b else sum 4 (fun r => agen r a b)
def gp (sh : Bool) := if sh then gSh else gTr
def hp (sh : Bool) := if sh then hSh else hTr
def check (sh : Bool) (a : Nat) :=
  val (gp sh) a == sum 4 (fun k => ac sh a (4*(a/4)+k)*val e (4*(a/4)+k)) &&
    (List.range 24).all fun b =>
      mat (hp sh) a b == sum 4 (fun k =>
        ac sh a (4*(a/4)+k)*mat tt (4*(a/4)+k) b +
        mat tt a (4*(b/4)+k)*ac sh b (4*(b/4)+k))
theorem actual_geometric_modes :
    (List.range 24).all (check false)=true ∧
    (List.range 24).all (check true)=true := by decide

structure Prep where
  z : Array Int
  d : Int

def ptr : Prep := ⟨zTr,250⟩
def psh : Prep := ⟨zSh,100⟩
def gtrC : Coeff := ⟨gTr,#[]⟩
def htrC : Coeff := ⟨#[],hTr⟩
def gshC : Coeff := ⟨gSh,#[]⟩
def hshC : Coeff := ⟨#[],hSh⟩
def row (p : Prep) (s : Coeff) (a w : Nat) :=
  sum 4 (fun k => mat s.t a (4*w+k)*val p.z (4*w+k))
def mean (p : Prep) (s : Coeff) := sum 24 fun a =>
  val p.z a*(p.d*val s.l a+sum 6 (row p s a))
def sid (p : Prep) (s : Coeff) (a b : Nat) :=
  p.d^2*mat s.t a b + val p.z b*(p.d*val s.l a + row p s a (a/4))
def inn (p : Prep) (x y : Coeff) (a : Nat) :=
  p.d^2*(val x.l a*val y.l a+sum 24 (fun b => mat x.t a b*mat y.t a b))+
  p.d*(val x.l a*sum 6 (row p y a)+val y.l a*sum 6 (row p x a))+
  sum 6 (fun w => row p x a w*row p y a (comp w))
def gram (p : Prep) (x y : Coeff) := sum 24 fun a =>
    p.d^2*inn p x y a+sum 4 (fun k => sid p x a (across a k)*sid p y (across a k) a)
def md (p : Prep) := 64*p.d^2
def gd (p : Prep) := 64^2*p.d^4
def weightP (p : Prep) (w : Nat) := sum 4 (fun k => (val p.z (4*w+k))^2)
def mob (p : Prep) := p.d^4-p.d^2*sum 6 (weightP p)+
   sum 3 (fun w => weightP p w*weightP p (comp w))

theorem normalizable : mob ptr=13160428 ∧ mob psh=687682 := by decide
theorem tr_packet_means : 125*mean ptr E=(204)*md ptr ∧
    125000*mean ptr T=(3267)*md ptr ∧
    125*mean ptr gtrC=(198)*md ptr ∧
    15625*mean ptr htrC=(-3366)*md ptr := by decide
theorem tr_squared_clock_grams : 15625*gram ptr E E=(53811)*gd ptr ∧
    15625000*gram ptr E T=(-4567101)*gd ptr ∧
    31250000000*gram ptr T T=(121803133857)*gd ptr := by decide
theorem tr_area_current_grams : 15625*gram ptr gtrC gtrC=(194034)*gd ptr ∧
    1953125*gram ptr gtrC htrC=(-4947867)*gd ptr ∧
    62500000000*gram ptr htrC htrC=(950803910151)*gd ptr := by decide
theorem sh_packet_means : 100*mean psh E=(163)*md psh ∧
    320000*mean psh T=(-19589)*md psh ∧
    50*mean psh gshC=(71)*md psh ∧
    16000*mean psh hshC=(7003)*md psh := by decide
theorem sh_squared_clock_grams : 2000*gram psh E E=(6881)*gd psh ∧
    800000*gram psh E T=(-233447)*gd psh ∧
    800000000*gram psh T T=(3081100983)*gd psh := by decide
theorem sh_area_current_grams : 10000*gram psh gshC gshC=(101849)*gd psh ∧
    1600000*gram psh gshC hshC=(1245581)*gd psh ∧
    256000000*gram psh hshC hshC=(4499829139)*gd psh := by decide
end LQG.Kinematics.KS.QSDTetraPositiveAreaModes
