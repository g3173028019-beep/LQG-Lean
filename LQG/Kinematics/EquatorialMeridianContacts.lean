import LQG.Kinematics.MeridianRationalParamCoverage
/-! The equatorial plane intersects every one of the four actual great-circle
edges at one and only one interior point, at distinct physical positions.
The normal height has linear term 2s and exact cubic remainder.
Consequently all four group-valued surface kicks can be prescribed locally;
the smooth compact interpolation on the physical plane is separate. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open Lean.Grind
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem equator (i:Arm) (s:R):(path i s).2.2=0 ↔ s=0:=by
  obtain ⟨a,b⟩:=i
  have e: (path (a,b) s).2.2=height s:=by cases a <;> rfl
  rw [e];unfold height;have d:=dunit s
  constructor <;> intro h <;> grind
theorem positive_side (i:Arm) (s:R):0<(path i s).2.2 ↔ 0<s:=by
  obtain ⟨a,b⟩:=i
  have e: (path (a,b) s).2.2=height s:=by cases a <;> rfl
  rw [e];unfold height
  have p:=Field.IsOrdered.inv_pos_iff.mpr (dpos s)
  constructor
  · intro q;rcases OrderedRing.mul_pos_iff.mp q with ⟨_,_⟩|⟨_,_⟩ <;> grind
  · intro q;exact OrderedRing.mul_pos (by grind) p
theorem transverse_jet (s:R):height s-2*s= -2*s*s*s*(1+s*s)⁻¹:=by
  have d:=dunit s;dsimp [height];grind
theorem separate_midpoints {i j:Arm} (e:path i (0:R)=path j 0):i=j:=by
  apply Classical.byContradiction;intro h
  exact different_open h (by grind) (by grind) e

/-- A real polynomial selector on the entire physical plane. On its
four physical equatorial contacts its value is exactly twice Kronecker
delta. It is not asserted to have compact support; a compact bump
equal to one on this finite set supplies that upgrade. -/
def select (i:Arm) (p:Point R):R:=
  let x:=if i.1 then p.2.1 else p.1
  if i.2 then x*(x-1) else x*(x+1)
theorem samples (i j:Arm):select i (path j (0:R))=if i=j then 2 else 0:=by
  rw [midpoint]
  rcases i with ⟨i,b⟩;rcases j with ⟨j,c⟩
  cases i <;> cases b <;> cases j <;> cases c <;> simp [select,horiz,pm] <;> grind
#print axioms equator
#print axioms transverse_jet
#print axioms samples
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
