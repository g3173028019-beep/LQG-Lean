import LQG.Geometry.HalfHeavyPairOperator
import LQG.Geometry.HalfSwapVolumeArm
import LQG.Geometry.MixedTripleMagneticCube
/-! The actual squared magnetic volume is the square of the
difference between the two half-to-heavy pairs, without commutation. -/
namespace LQG.Geometry.MixedVolumePairDifference
open Lean.Grind LQG.Geometry.MixedLegMagneticCasimir LQG.Geometry.MixedTripleMagneticArms
open LQG.Geometry.PhysicalPauliPermutations (pauli)
open LQG.Geometry.HalfHeavyPairOperator (T)
variable {R:Type} [CommRing R]
abbrev Tri (R:Type):=Nat→Nat→Row R
def scalar (r:R) (f:Tri R):Tri R:=fun p q a b=>r*f p q a b
def swap (f:Tri R):Tri R:=fun p q a b=>f p q b a
def diff (f:Tri R):Tri R:=fun p q a b=>T (fun k r s=>f r s k b) a p q-T (fun k r s=>f r s a k) b p q
theorem swap_swap (f:Tri R):swap (swap f)=f:=rfl
theorem swap_sc (r:R) (f:Tri R):swap (scalar r f)=scalar r (swap f):=rfl
theorem diff_s (r:R) (f:Tri R):diff (scalar r f)=scalar r (diff f):=by
 have scale (g:Bool→Wave R) (b:Bool) (p q:Nat):
     T (fun k=>LQG.Geometry.MixedTripleMagneticCube.sc r (g k)) b p q=r*T g b p q:=by
    cases b <;> simp only [T,LQG.Geometry.MixedTripleMagneticCube.zs,LQG.Geometry.MixedTripleMagneticCube.ex,
      LQG.Geometry.MixedTripleMagneticCube.fx,LQG.Geometry.MixedTripleMagneticCube.sc] <;> grind
 funext p q a b;unfold diff scalar
 have h:=scale (fun k n m=>f n m k b) a p q
 have t:=scale (fun k n m=>f n m a k) b p q
 change T (fun k n m=>r*f n m k b) a p q=r*T (fun k n m=>f n m k b) a p q at h
 change T (fun k n m=>r*f n m a k) b p q=r*T (fun k n m=>f n m a k) b p q at t
 rw [h,t];grind
theorem reverse (f:Tri R):swap (diff f)=scalar (-1) (diff (swap f)):=by
 funext p q a b;unfold swap diff scalar;grind
theorem grasp (i:R) (ii:i*i= -1) (f:Tri R):
 LQG.Geometry.MixedTripleMagneticCube.raw i f=scalar i (diff (swap f)):=by
 funext p q a b
 simp only [LQG.Geometry.MixedTripleMagneticCube.raw, LQG.Geometry.HalfSwapVolumeArm.oriented i ii]
 unfold scalar diff swap
 rw [←LQG.Geometry.HalfHeavyPairOperator.from_pauli i ii,←LQG.Geometry.HalfHeavyPairOperator.from_pauli i ii]
 cases a <;> cases b <;> simp only [LQG.Geometry.HalfHeavyPairOperator.raw,first,second,LQG.Geometry.HalfSwapVolumeArm.swap,pauli] <;> grind
theorem square (i:R) (ii:i*i= -1) (f:Tri R):
 LQG.Geometry.MixedTripleMagneticCube.raw i (LQG.Geometry.MixedTripleMagneticCube.raw i f)=diff (diff f):=by
 rw [grasp i ii,grasp i ii,swap_sc,reverse,swap_swap,diff_s,diff_s]
 funext p q a b;unfold scalar;grind
#print axioms square
end LQG.Geometry.MixedVolumePairDifference
