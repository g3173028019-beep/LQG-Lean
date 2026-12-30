import LQG.Geometry.UnequalCutIdentification
import LQG.Geometry.UnequalBidiagonalGrasps
/-! Assemble the native Schwinger derivatives and the actual four-spin
Haar chart. The same constants A,C,E govern both pair operators, for
either orientation and arbitrary label order (including forced factors). -/
namespace LQG.Geometry.UnequalMeasuredChart
open Lean.Grind Std
open LQG.Geometry.SchwingerShapeReduction LQG.Geometry.UnequalShapeEnvelope
open LQG.Geometry.FourFaceMatchingSpace LQG.Geometry.UnequalCutIdentification
open LQG.Geometry.UnequalBidiagonalGrasps
open LQG.Geometry.UnequalPhysicalContraction (physical)
attribute [local instance] Semiring.natCast
def phi (m:Spins) (h k:Nat) (z:Boundary Rat):Rat:=
 basis (off m .ab+h) (off m .ac+k) (off m .ad) (off m .bc) (off m .bd+k) (off m .cd+h) z
def P01 (m:Spins) (h k:Nat) (z:Boundary Rat):Rat:=
 physical (off m .ab+h) (off m .ac+k) (off m .ad) (off m .bc) (off m .bd+k) (off m .cd+h) z
def P02 (m:Spins) (h k:Nat) (z:Boundary Rat):Rat:=
 physicalAC (off m .ab+h) (off m .ac+k) (off m .ad) (off m .bc) (off m .bd+k) (off m .cd+h) z
def lambda (m:Spins) (n:Nat):Rat:=let v:Rat:=(off m .ab:Rat)+n; v*(v+(C m:Rat)+(E m:Rat)+1)
def eta (m:Spins) (n:Nat):Rat:=let v:Rat:=off m .ac; v*(v+2*(n:Rat)+(A m:Rat)+(E m:Rat)+1)
def ld (m:Spins) (n k:Nat):Rat:=lambda m n-(k:Rat)*((k:Rat)+(C m:Rat)+(E m:Rat)+1)
def md (m:Spins) (n k:Nat):Rat:=eta m n+(k:Rat)*(2*(n:Rat)+(A m:Rat)+(E m:Rat)+1-(k:Rat))
theorem opposite (m:Spins) (e:Edge):off m e=0 ∨ off m (opp e)=0:=by cases e <;> simp only [off,opp,edgeEnds] <;> omega
theorem hop (p q k:Nat) (zero:p=0 ∨ q=0):
 ((p:Rat)+(k:Rat))*((q:Rat)+(k:Rat))=(k:Rat)*((k:Rat)+((p+q:Nat):Rat)):=by
 rcases zero with rfl|rfl <;> simp only [Semiring.natCast_zero,Semiring.natCast_add] <;> grind
theorem diags (m:Spins) (h k:Nat):
 diag (R:=Rat) (off m .ab+h) (off m .ac+k) (off m .ad) (off m .bc) (off m .bd+k)=ld m (h+k) k ∧
 diag (R:=Rat) (off m .ac+k) (off m .ab+h) (off m .ad) (off m .bc) (off m .cd+h)=md m (h+k) k:=by
 simp only [diag,ld,md,lambda,eta,A,C,E,Semiring.natCast_add];constructor <;> grind

theorem abstep (m:Spins) (h k:Nat) (z:Boundary Rat):
 P01 m h (k+1) z=ld m (h+(k+1)) (k+1)*phi m h (k+1) z+
 (((k:Rat)+1)*((k:Rat)+1+(C m:Rat)))*phi m (h+1) k z:=by
 have ok:off m .ad=0∨off m .bc=0:=opposite m .ad
 have alg:=neighboring (off m .ab+h) (off m .ac+k) (off m .ad) (off m .bc) (off m .bd+k) (off m .cd+h) ok z
 have co:=hop (off m .ac) (off m .bd) (k+1) (opposite m .ac)
 have dd:=(diags m h (k+1)).1
 simp only [P01,phi,Nat.add_assoc] at alg ⊢
 rw [alg,dd];simp only [C,Semiring.natCast_add,Semiring.natCast_succ] at co ⊢
 exact (show _+_*_= _+_*_ by rw [show ((off m .ac:Rat)+(k:Rat)+1)*((off m .bd:Rat)+(k:Rat)+1)
   =((k:Rat)+1)*((k:Rat)+1+((off m .ac:Rat)+(off m .bd:Rat))) by grind])

theorem acstep (m:Spins) (h k:Nat) (z:Boundary Rat):
 P02 m (h+1) k z=md m ((h+1)+k) k*phi m (h+1) k z+
 (((h:Rat)+1)*((h:Rat)+1+(A m:Rat)))*phi m h (k+1) z:=by
 have ok:off m .ad=0∨off m .bc=0:=opposite m .ad
 have alg:=other_step (off m .ab+h) (off m .ac+k) (off m .ad) (off m .bc) (off m .bd+k) (off m .cd+h) ok z
 have co:=hop (off m .ab) (off m .cd) (h+1) (opposite m .ab)
 have dd:=(diags m (h+1) k).2
 rw [Nat.add_assoc h 1 k] at dd
 simp only [P02,phi,Nat.add_assoc] at alg ⊢
 rw [alg,dd];simp only [A,Semiring.natCast_add,Semiring.natCast_succ] at co ⊢
 exact (show _+_*_= _+_*_ by rw [show ((off m .ab:Rat)+(h:Rat)+1)*((off m .cd:Rat)+(h:Rat)+1)
   =((h:Rat)+1)*((h:Rat)+1+((off m .ab:Rat)+(off m .cd:Rat))) by grind])

theorem ends (m:Spins) (n:Nat) (z:Boundary Rat):
 P01 m n 0 z=ld m n 0*phi m n 0 z ∧ P02 m 0 n z=md m n n*phi m 0 n z:=by
 have o:off m .ad=0∨off m .bc=0:=opposite m .ad
 have ab:=nohop (off m .ab+n) (off m .ac) (off m .ad) (off m .bc) (off m .bd) (off m .cd+n) o (opposite m .ac) z
 have ac:=other_stop (off m .ab) (off m .ac+n) (off m .ad) (off m .bc) (off m .bd+n) (off m .cd) o (opposite m .ab) z
 have d1:=(diags m n 0).1;have d2:=(diags m 0 n).2
 simpa only [P01,P02,phi,Nat.add_zero,Nat.zero_add] using And.intro (ab.trans (congrArg (fun D=>D*_) d1)) (ac.trans (congrArg (fun D=>D*_) d2))
#print axioms abstep
#print axioms acstep
#print axioms ends
end LQG.Geometry.UnequalMeasuredChart
