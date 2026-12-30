import LQG.Geometry.CubicHalfVolume

/-! At a cubic embedded six-valent vertex, changing only the last tangent
from (0,0,-1) to (1/k,1/k,-1) changes its oriented grasp. Use homogeneous
integer coordinates (1,1,-k), k>0: positive rescaling of a tangent does not
change a triple sign. Every determinant is computed; signs are not
fitted to a matrix or chosen from unrelated orientation assignments. -/
namespace LQG.Geometry.CubicHalfTangentResolution
open LQG.Geometry.CubicHalfGauss LQG.Geometry.CubicHalfVolume
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
abbrev V3 := Int×Int×Int
abbrev Triple := Nat×Nat×Nat
def tangent (r k:Int) : Nat→V3
  | 0 => (1,0,0)
  | 1 => (-1,0,0)
  | 2 => (0,1,0)
  | 3 => (0,-1,0)
  | 4 => (0,0,1)
  | 5 => (r,r,-k)
  | _ => (0,0,0)
def det3 (a b c:V3) : Int :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-
  a.2.1*(b.1*c.2.2-b.2.2*c.1)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
def tris : List Triple :=
 [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
  (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]
def allTriples := (List.range 6).flatMap (fun i=>(List.range 6).flatMap
  (fun j=>(List.range 6).filterMap (fun k=>if i<j ∧ j<k then some (i,j,k) else none)))
theorem triples_exhaustive : tris=allTriples := by decide
def detList (r k:Int) := tris.map (fun t=>det3 (tangent r k t.1) (tangent r k t.2.1) (tangent r k t.2.2))
theorem determinants (r k:Int) :
  detList r k=[0,0,0,0,0,1,-k,-1,k,-r,0,-1,k,1,-k,r,0,0,r,-r] := by
  simp [detList,tris,det3,tangent]
def sign (z:Int) : Int := if z<0 then -1 else if z=0 then 0 else 1
def weights : List Int := [0,0,0,0,0,1,-1,-1,1,-1,0,-1,1,1,-1,1,0,0,1,-1]
theorem tilted_weights (k:Int) (hk:0<k) : (detList 1 k).map sign=weights := by
  rw [determinants]
  have a:sign k=1 := by simp [sign];omega
  have b:sign (-k)= -1 := by simp [sign];omega
  simp [weights,a,b,show sign 0=0 by decide,show sign 1=1 by decide,show sign (-1)= -1 by decide]
def orientedK (v:Nat→Int) (p:Nat) : Int :=
  ((tris.zip weights).map (fun tw=>tw.2*alternating v tw.1.1 tw.1.2.1 tw.1.2.2 p)).sum

def targetColumn (a p:Nat) : Int := match a with
  | 0 => 4*channel 1 p-4*channel 2 p+8*channel 4 p
  | 1 => -12*channel 0 p-4*channel 3 p
  | 2 => 12*channel 0 p+4*channel 3 p
  | 3 => 4*channel 1 p-4*channel 2 p
  | 4 => -48*channel 0 p
  | _ => 0
def extra (v:Nat→Int) (p:Nat) :=
  -alternating v 0 4 5 p+alternating v 1 4 5 p+
   alternating v 2 4 5 p-alternating v 3 4 5 p

theorem physical_decomposition (v:Nat→Int) (p:Nat) :
    orientedK v p=K v p+extra v p := by
  simp [orientedK,tris,weights,K,extra,List.zip]
  <;> omega

theorem extra_action :
  (List.range 5).all (fun a=>(List.range 64).all (fun p=>
    extra (channel a) p == targetColumn a p-physicalAction a p))=true := by decide

/-- Actual Pauli triple action, including all previously nonzero triples
and the four new ones; no full spectral diagonalization is assumed. -/
theorem full_action (a p:Nat) (ha:a<5) (hp:p<64) :
    orientedK (channel a) p=targetColumn a p := by
  rw [physical_decomposition,true_action _ _ ha hp]
  have h:=List.all_eq_true.mp extra_action a (List.mem_range.mpr ha)
  have h':extra (channel a) p=targetColumn a p-physicalAction a p :=
    beq_iff_eq.mp (List.all_eq_true.mp h p (List.mem_range.mpr hp))
  omega

def tiltBlock (v:Fin 5→Int) : Fin 5→Int :=
  fun i=>match i.val with
  | 0 => -12*v 1+12*v 2-48*v 4
  | 1 => 4*v 0+4*v 3
  | 2 => -4*v 0-4*v 3
  | 3 => -4*v 1+4*v 2
  | _ => 8*v 0
theorem tilted_kernel (v:Fin 5→Int) :
    (∀i,tiltBlock v i=0) ↔ (v 0=0 ∧ v 3=0 ∧ v 4=0 ∧ v 1=v 2) := by
  constructor
  · intro h
    have a:=h 0;have b:=h 1;have d:=h 3;have e:=h 4
    change -12*v 1+12*v 2-48*v 4=0 at a
    change 4*v 0+4*v 3=0 at b
    change -4*v 1+4*v 2=0 at d
    change 8*v 0=0 at e
    omega
  · rintro ⟨a,b,c,d⟩ i
    unfold tiltBlock
    split <;> omega

/-- Squared block on the S,M_z plane. The two roots of det(xI-Q²)
are 4−√13 and 4+√13; multiplying by 64 clears the 1/8 spin factors.
The K images give the paired eigenspaces, orthogonal to the 1D kernel. -/
theorem plane_action (v:Fin 5→Int) (h1:v 1=0) (h2:v 2=0) (h4:v 4=0) :
    tiltBlock (tiltBlock v) 0= -480*v 0-96*v 3 ∧
    tiltBlock (tiltBlock v) 3= -32*v 0-32*v 3 ∧
    tiltBlock (tiltBlock v) 1=0 ∧ tiltBlock (tiltBlock v) 2=0 ∧ tiltBlock (tiltBlock v) 4=0 := by
  change (-12*(4*v 0+4*v 3)+12*(-4*v 0-4*v 3)-48*(8*v 0) = _) ∧
    (-4*(4*v 0+4*v 3)+4*(-4*v 0-4*v 3) = _) ∧
    (4*(-12*v 1+12*v 2-48*v 4)+4*(-4*v 1+4*v 2)=_) ∧
    (-4*(-12*v 1+12*v 2-48*v 4)-4*(-4*v 1+4*v 2)=_) ∧
    8*(-12*v 1+12*v 2-48*v 4)=_
  omega

theorem plane_char (x:Int) :
    (8*x-60)*(8*x-4)-12*4=64*(x^2-8*x+3) := by grind

#print axioms tilted_weights
#print axioms full_action
#print axioms tilted_kernel
#print axioms plane_action
#print axioms plane_char
end LQG.Geometry.CubicHalfTangentResolution
