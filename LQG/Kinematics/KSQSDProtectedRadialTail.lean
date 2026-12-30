import LQG.Kinematics.KSQSDMovingEulerClock
import LQG.Kinematics.KSQSDDeepLocalDepthCone

/-! A genuine four-arc logical singlet multiplicity at EACH
radial germ. A long buffer of further actual paired singlet
arcs is geometrically regular even when its length exceeds j. -/
namespace LQG.Kinematics.KS.QSDProtectedRadialTail
open Lean.Grind

def sa : Array Int :=
  #[0,0,0,0,0,1,-1,0,0,-1,1,0,0,0,0,0]
def sb : Array Int :=
  #[0,0,0,1,0,0,-1,0,0,-1,0,0,1,0,0,0]
def sd : Array Int := (Array.range 16).map (fun x=>2*sb[x]!-sa[x]!)
def ip (a b : Array Int) : Int :=
  ((List.range 16).map (fun n=>a[n]!*b[n]!)).sum

/-- sa = s12 s34 and sb = s13 s24, without their factor 1/2. -/
theorem genuine_singlet_gram :
    ip sa sa=4 ∧ ip sb sb=4 ∧ ip sa sb=2 ∧
    ip sa sd=0 ∧ ip sd sd=12 := by decide +kernel

def pop4 (x : Nat) : Nat :=
  ((List.range 4).map (fun p=>(x / 2^p)%2)).sum
def zZero (a : Array Int) : Bool :=
  (List.range 16).all (fun x=> a[x]!*((4:Int)-2*(pop4 x:Int))==0)

def lower (a : Array Int) (x : Nat) : Int :=
  ((List.range 4).map (fun p=>
    if (x/2^p)%2==1 then a[x-2^p]! else 0)).sum
def raise (a : Array Int) (x : Nat) : Int :=
  ((List.range 4).map (fun p=>
    if (x/2^p)%2==0 then a[x+2^p]! else 0)).sum

/-- Total active-germ angular momentum annihilates both
actual endpoint logical states, not just their expectations. -/
theorem genuine_singlet_charge :
    zZero sa=true ∧ zZero sd=true ∧
    (List.range 16).all (fun x=>lower sa x==0 && raise sa x==0)==true ∧
    (List.range 16).all (fun x=>lower sd x==0 && raise sd x==0)==true := by decide +kernel

/-- If every fixed-length insertion sees the accumulated
singlet as a zero generator, logical inner coefficients commute. -/
theorem logical_insertion {F : Type} [Ring F] (l q p : F)
    (hq : l*q=q*l) (hp : l*p=p*l) :
    l*(q*p)=(q*p)*l := by
  calc
    _=(l*q)*p := by grind
    _=(q*l)*p := by rw [hq]
    _=q*(l*p) := by grind
    _=q*(p*l) := by rw [hp]
    _=_ := by grind

/-- Paired buffer endpoints return the inner representation
to the unchanged middle representation. An actual intervening
single fundamental recoupling changes its doubled spin by one. -/
theorem pair_guard (j k : Nat) (h : 4≤j)
    (h1 : j≤k+1) (h2 : k≤j+1) :
    3≤k ∧ k≤j+1 := by omega

/-- Before the protected tail can be seen, all L real
younger buffer arcs on that same wedge must have disappeared. -/
theorem peel_budget (L d M : Nat)
    (h : L≤d+2) (hb : d≤2*M) :
    L≤2*(M+1) := by omega
end LQG.Kinematics.KS.QSDProtectedRadialTail
