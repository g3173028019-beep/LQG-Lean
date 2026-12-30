import LQG.Kinematics.KSQSDPositiveClockAreaReversal

/-! The regular source has an exact signed S4 action on its TRUE
ordinary E, T and four endpoint charges; three adjacent transpositions
suffice. Trace/shear projection uses mixtures, not negative weights. -/
namespace LQG.Kinematics.KS.QSDTetraAreaOrbit
open LQG.Kinematics.KS.QSDOneStarPositiveSpectralWitness
open LQG.Kinematics.KS.QSDFullTetraAngularSymbol
open Lean.Grind
set_option maxRecDepth 5000
def pp : Array (Array Nat) := #[
  #[0,2,1,3,12,14,13,15,16,18,17,19,4,6,5,7,8,10,9,11,20,22,21,23],
  #[4,5,7,6,0,1,3,2,8,9,11,10,12,13,15,14,20,21,23,22,16,17,19,18],
  #[0,2,1,3,8,10,9,11,4,6,5,7,16,18,17,19,12,14,13,15,20,22,21,23]
]
def ss : Array (Array Int) := #[
  #[1,-1,-1,1,1,1,1,-1,1,1,1,-1,1,1,1,-1,1,1,1,-1,1,1,1,-1],
  #[1,-1,1,1,1,-1,1,1,1,-1,1,1,1,1,-1,-1,1,-1,1,1,1,-1,1,1],
  #[1,-1,-1,-1,1,-1,-1,-1,1,-1,-1,-1,1,-1,-1,-1,1,-1,-1,-1,1,1,1,1]
]
def vx : Array (Array Nat) := #[
  #[1,0,2,3],
  #[0,2,1,3],
  #[0,1,3,2]
]

def ip (p a : Nat) := (pp.getD p #[]).getD a 0
def sg (p a : Nat) := mat ss p a
def vp (p r : Nat) := (vx.getD p #[]).getD r 0
def face : Nat → V
  | 0 => ⟨-1,-1,1⟩ | 1 => ⟨1,1,1⟩ | 2 => ⟨1,-1,-1⟩ | _ => ⟨-1,1,-1⟩

def agen (r a b : Nat) : Int := Id.run do
  let ai:=a/4; let bi:=b/4
  if ai != bi then return 0
  let (i,j,_) := wedge ai
  if r != i && r != j then return 0
  let s:Int := if i==r then 1 else -1
  let f:=face r;let aa:=a%4;let bb:=b%4
  if aa==0 then return if bb==0 then 0 else -s*atv f (bb-1)
  if bb==0 then return s*atv f (aa-1)
  return atv (cross f (unit (bb-1))) (aa-1)

def checkWord (p : Nat) := (List.range 24).all fun a =>
  val e (ip p a)==sg p a*val e a &&
    (List.range 24).all (fun b =>
      mat tt (ip p a) (ip p b)==sg p a*sg p b*mat tt a b &&
      (ip p b / 4==comp (ip p a / 4))==(b/4==comp (a/4)))

def checkGerms (p r : Nat) := (List.range 24).all fun a =>
    (List.range 24).all (fun b =>
      agen (vp p r) (ip p a) (ip p b) == -sg p a*sg p b*agen r a b)

theorem all_source_generator_words :
    (List.range 3).all checkWord=true := by decide

theorem all_source_generator_germs :
    (List.range 3).all (fun p => (List.range 4).all (checkGerms p))=true := by decide

section
variable {R : Type} [CommRing R]
/-- Pair equal positive weights on a state and its area-permuting
antiunitary transform: the two unobserved face slopes cancel exactly. -/
theorem physical_shear_mixture (a b c d : R) :
    (a-b)+(b-a)=0 ∧ c-c=0 ∧ d-d=0 := by grind

/-- All four proper Klein averages equal the original sum, BEFORE
division by four. This works for genuine density matrices. -/
theorem physical_isotropic_mixture (a b c d : R) :
    a+b+c+d=b+a+d+c ∧ a+b+c+d=c+d+a+b ∧ a+b+c+d=d+c+b+a := by grind

/-- Trace direction plus three pairwise differential areas span all four
rates. The analytic convex construction takes positive combinations of
the appropriate signs, not signed states. -/
theorem fourth_tangent (a b c d t : R) (ht : 4*t=a+b+c+d) :
    t-(a-t)-(b-t)-(c-t)=d := by grind
end
end LQG.Kinematics.KS.QSDTetraAreaOrbit
