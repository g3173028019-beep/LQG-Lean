import LQG.Geometry.SpinOneShapeTomography
/-! A spin-one counterexample to the four-half-spin tomography rule.
Two different pure tetrahedral geometries have identical *full*
distributions of every face-pair angle and of the signed triple product.
An ordered observable resolves them, with a macroscopic normalized contrast. -/
namespace LQG.Geometry.SpinOneHiddenHandedness
open Lean.Grind LQG.Geometry.SpinOneShapeOperators LQG.Geometry.SpinOneShapeAlgebra
open LQG.Geometry.SpinOneShapeReadout LQG.Geometry.SpinOneShapeTomography
set_option maxHeartbeats 1000000
variable {R:Type} [CommRing R]
def sample (t:R) : Pure R := ⟨⟨1,0,0⟩,⟨0,0,t⟩⟩
/-- Hatted projectors weigh 216 times the physical probabilities before
normalizing the magnetic state. The values listed are divided only by 216,
so their sum is the full magnetic norm 189. -/
theorem all_angles (t:R) (ht:t*t=1) :
   (re (projS xa) (sample t),re (projT xa) (sample t),re (projU xa) (sample t))=
     (216*9,0,216*180) ∧
   (re (projS Y) (sample t),re (projT Y) (sample t),re (projU Y) (sample t))=
     (216*101,216*78,216*10) ∧
   (re (projS Z) (sample t),re (projT Z) (sample t),re (projU Z) (sample t))=
     (216*101,216*78,216*10) := by
 simp only [re,true_inner,dot,projS,projT,projU,xa,X,Y,Z,add,mul,sub,sample,Prod.mk.injEq];grind

/-- All integer powers of the real antisymmetric generator K reduce by
K³=−108K. Signed volume Q=iK/6 consequently has spectrum 0,±√3. -/
def powK (n:Nat) (v:Amp R) : Amp R := match n with
 | 0=>v | n+1=>K (powK n v)
theorem recurrence (n:Nat) (v:Amp R) : powK (n+3) v=mul (-108) (powK (n+1) v) := by
 exact cubic (powK n v)

/-- The physical norm, first and second signed-volume moments are the
same at both signs. After normalization, P(q=0)=85/189 and
P(q=+√3)=P(q=−√3)=52/189. But the last Hermitian commutator separates
them: <i[D01,D12²]>=±20/21. Here comm X (sqr Y) has 36 times that scale. -/
theorem orientation_data (t:R) (ht:t*t=1) :
    re id (sample t)=189 ∧ ori K (sample t)=0 ∧
    -re (sqr K) (sample t)=11232 ∧
    ori (comm (sqr X) Y) (sample t)=0 ∧
    ori (comm X (sqr Y)) (sample t)=6480*t := by
 simp only [re,ori,sqr,comm,K_action,true_inner,dot,X,Y,sub,sample,id];grind

theorem right_left (hpos:(0:R)≠2) : density (sample (1:R))≠density (sample (-1:R)) := by
 intro he;have h:=congrArg (fun d:Record R=>d.h) he
 change (1:R)*1-0*0=1*(-1)-0*0 at h
 have e:(1:R)= -1 := by
   calc (1:R) = 1*1-0*0 := by grind
        _ = 1*(-1)-0*0 := h
        _ = -1 := by grind
 apply hpos
 calc (0:R)=1+(-1) := by grind
      _=1+1 := by rw [←e]
      _=2 := by grind
#print axioms all_angles
#print axioms orientation_data
end LQG.Geometry.SpinOneHiddenHandedness
