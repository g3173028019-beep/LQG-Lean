import LQG.Kinematics.FourActualPlanarArms
/-! The rational paths really are four distinct embedded edges of a spatial
graph over ordinary real coordinates: no path self-intersects and distinct
open arms cannot intersect. This supplements the explicit orientation-
reversing parameter involution used for the Gauss-versus-Diff example. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Geometry
universe u
open Lean.Grind
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem den_positive (b:Bool) (s:R):0<den b s:=by
  have q:=OrderedRing.sq_nonneg (a:=s)
  cases b <;> dsimp [den] <;> grind
theorem nonzero_den:DenOK R:=fun b s=>fun e=>by have p:=den_positive b s;rw [e] at p;grind

theorem arm_injective (a:Arm) {s t:R} (eq:arm a s=arm a t):s=t:=by
  obtain ⟨b,c⟩:=a
  have hs:=Field.mul_inv_cancel (nonzero_den c s)
  have ht:=Field.mul_inv_cancel (nonzero_den c t)
  have xx:=congrArg Prod.fst eq;have yy:=congrArg (fun p:Point R=>p.2.1) eq
  have X:dx c s=dx c t:=by cases b <;> dsimp [arm,mirror] at xx <;> grind
  change dy c s=dy c t at yy
  cases c with
  | true=>
    have f (p:R):2*dy true p=p*(5+dx true p):=by
      have h:=Field.mul_inv_cancel (nonzero_den true p);dsimp [dx,dy,den] at *;grind
    have pay:(5+dx true s)*den true s=40:=by dsimp [dx,den] at hs ⊢;grind
    have fs:=f s;have ft:=f t;rw [←X,←yy] at ft;grind
  | false=>
    have f (p:R):dy false p=2*p*(5-dx false p):=by
      have h:=Field.mul_inv_cancel (nonzero_den false p);dsimp [dx,dy,den] at *;grind
    have pay:(5-dx false s)*den false s=10:=by dsimp [dx,den] at hs ⊢;grind
    have fs:=f s;have ft:=f t;rw [←X,←yy] at ft;grind

private theorem sign (s:R) (hs:s*s<1):
    0<dx true s-3 ∧ dx false s-3<0:=by
  have ip (b:Bool):0<(den b s)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (den_positive b s)
  have p (b:Bool):0<(1-s*s)*(den b s)⁻¹:=OrderedRing.mul_pos (by grind) (ip b)
  have ht:=Field.mul_inv_cancel (nonzero_den true s)
  have hf:=Field.mul_inv_cancel (nonzero_den false s)
  have qt:=p true;have qf:=p false
  dsimp [dx,den] at *
  constructor <;> grind
theorem disjoint_arms (a b:Arm) (ne:a≠b) (s t:R) (hs:s*s<1) (ht:t*t<1):arm a s≠arm b t:=by
  obtain ⟨a,x⟩:=a;obtain ⟨b,y⟩:=b
  have fs:=sign s hs;have ft:=sign t ht
  cases a <;> cases b
  · intro h;have e:=congrArg Prod.fst h;cases x <;> cases y <;> dsimp [arm,mirror] at e <;> grind
  · exact distinct_carriers nonzero_den (by grind) (by grind) x y s t (by grind)
  · exact fun h=>distinct_carriers nonzero_den (by grind) (by grind) y x t s (by grind) h.symm
  · intro h;have e:=congrArg Prod.fst h;cases x <;> cases y <;> dsimp [arm,mirror] at e <;> grind
#print axioms den_positive
#print axioms arm_injective
#print axioms disjoint_arms
end LQG.Kinematics.PetalOrientation.ArmReflection.Geometry
