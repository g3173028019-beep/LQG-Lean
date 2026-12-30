import LQG.Geometry.FourRaySpinorDressing
/-! The actual four-effective-spin-1/2 block inside eight arbitrarily
large face representations. On this block the collective pi rotations
i sigma_j are exactly i times twice the collective flux generators.
Their products hence give 4 J_A dot J_B. Not valid on the other blocks. -/
namespace LQG.Geometry.DressedFourRayGrasps
open Lean.Grind Std
open LQG.Geometry.SchwingerShapeReduction (Leg)
open LQG.Geometry.CoherentMatchingTensor (bracket)
open LQG.Geometry.ComplexFrameProjection (Frame det act)
open LQG.Geometry.FourRaySpinorDressing
variable {R:Type} [CommRing R]
inductive Axis | x | y | z
def pauli (i:R):Axis→Frame R
 | .x=>⟨0,i,i,0⟩ | .y=>⟨0,1,-1,0⟩ | .z=>⟨i,0,0,-i⟩
def idF:Frame R:=⟨1,0,0,1⟩
theorem units (i:R) (ii:i*i= -1) (a:Axis):det (pauli i a)=1:=by cases a <;> simp only [det,pauli] <;> grind
theorem idunit:det (idF:Frame R)=1:=by unfold det idF;grind
inductive Pair | ab | ac
def hit:Pair→Leg→Bool
 | .ab,.a|.ab,.b|.ac,.a|.ac,.c=>true | _,_=>false
def turn (i:R) (p:Pair) (a:Axis) (j:Leg):Frame R:=if hit p j then pauli i a else idF
def shift (i:R) (ii:i*i= -1) (p:Pair) (a:Axis):Word R:=
 .shift (turn i p a) (fun j=>by unfold turn;split <;> first | exact units _ ii _ | exact idunit)
def D (i:R) (ii:i*i= -1) (p:Pair):Word R:=
 .lin (-1) (-1) (shift i ii p .x) (.lin 1 1 (shift i ii p .y) (shift i ii p .z))
def comm (i:R) (ii:i*i= -1):Word R:=
 .lin 1 (-1) (.comp (D i ii .ab) (D i ii .ac)) (.comp (D i ii .ac) (D i ii .ab))

theorem bond01 (i:R) (ii:i*i= -1) (p q:R):
 baseWord (D i ii .ab) (state p q)=state (-3*p-2*q) q:=by
 funext z
 simp only [D,shift,baseWord,state,U,V,transform,turn,hit,Bool.false_eq_true,ite_false,ite_true,pauli,idF,act,bracket]
 grind
theorem bond02 (i:R) (ii:i*i= -1) (p q:R):
 baseWord (D i ii .ac) (state p q)=state p (-2*p-3*q):=by
 funext z
 simp only [D,shift,baseWord,state,U,V,transform,turn,hit,Bool.false_eq_true,ite_false,ite_true,pauli,idF,act,bracket]
 grind
theorem skew (i:R) (ii:i*i= -1) (p q:R):
 baseWord (comm i ii) (state p q)=state (4*p+8*q) (-8*p-4*q):=by
 funext z;simp only [comm,baseWord,bond01,bond02,state];grind
theorem actual (i:R) (ii:i*i= -1) (m:Leg→Nat) (p q:R):
 twinWord (.comp (comm i ii) (comm i ii)) (lift m (state p q))=
 fun z=>(-48:R)*lift m (state p q) z:=by
 rw [all_words];simp only [baseWord,skew];funext z;unfold lift state;grind
#print axioms bond01
#print axioms actual
end LQG.Geometry.DressedFourRayGrasps
