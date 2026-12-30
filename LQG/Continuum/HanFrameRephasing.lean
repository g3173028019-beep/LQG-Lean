import LQG.Continuum.PolarLinkRephasing
/-! Exact replacement of all compact half-frame factors by shared link
rotations, simultaneously on every plaquette. Rephasing is inside the
untruncated spin-n compression, before taking any bound or saddle limit. -/
noncomputable section
open Matrix Finset MeasureTheory
namespace LQG.Continuum.HanPolar
open LQG.SpinFoam.Magnetic
open CubeStar BoostRadial PolarHaar LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Edge
variable {V:Type*}[AddCommGroup V]
abbrev Fld (V:Type*):=V→Half→Frame
def retag (X:Fld V)(R:HRot V):Fld V:=fun v h=>X v h*embed (R v h)
def rel (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4)(X:Fld V):Frame:=
 let x:=v+siteStep δ d k
 (X x (corner d k).1)⁻¹ *X x (corner d k).2
def spinFactor (δ:Axis→V)(g:ℝ)(n:ℕ)(v:V)(d:Plane)(X:Fld V)(U:Links V)(k:Fin 4):Matrix (MagIx n) (MagIx n) ℂ:=
 phi g n (rel δ v d k X)*Spin.D n (brot δ v d k U)
theorem rel_retag (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4)(X:Fld V)(R:HRot V):
 rel δ v d k (retag X R)=embed (rIn δ R v d k)⁻¹*rel δ v d k X*embed (rOut δ R v d k):=by
  simp [rel,retag,rIn,rOut,_root_.mul_inv_rev,map_inv,mul_assoc]
theorem spin_retag (δ:Axis→V)(g:ℝ)(n:ℕ)(v:V)(d:Plane)(X:Fld V)(R:HRot V)(U:Links V)(k:Fin 4):
 spinFactor δ g n v d (retag X R) U k=
 Spin.D n (rIn δ R v d k)⁻¹*spinFactor δ g n v d X (rotateLinks δ R U) k*Spin.D n (rIn δ R v d (move k)):=by
  rw [spinFactor,spinFactor,rel_retag,phi_compact_bi,shared_link_rephasing]
  simp only [Spin.Dmul,Matrix.mul_assoc]
  have hc:Spin.D n (rIn δ R v d (move k))⁻¹*Spin.D n (rIn δ R v d (move k))=1:=by rw [←Spin.Dmul,inv_mul_cancel,D_one]
  rw [hc,Matrix.mul_one]
theorem spin_face_retag (δ:Axis→V)(g:ℝ)(n:ℕ)(v:V)(d:Plane)(X:Fld V)(R:HRot V)(U:Links V):
 (ringWord (spinFactor δ g n v d (retag X R) U)).trace=
 (ringWord (spinFactor δ g n v d X (rotateLinks δ R U))).trace:=by
  have E:spinFactor δ g n v d (retag X R) U=
   (fun k=>Spin.D n (rIn δ R v d k)⁻¹*spinFactor δ g n v d X (rotateLinks δ R U) k*Spin.D n (rIn δ R v d (move k))):=by
    funext k;exact spin_retag _ _ _ _ _ _ _ _ k
  rw [E];exact trace_rephase _ _ _
def microFace (δ:Axis→V)(A:ℕ)(l g:ℝ)(v:V)(d:Plane)(X:Fld V)(U:Links V):ℂ:=
 observe A l (fun n=> (ringWord (spinFactor δ g (n.val+1) v d X U)).trace/(((n.val+1:ℕ):ℂ)+1))
theorem face_retag (δ:Axis→V)(A:ℕ)(l g:ℝ)(v:V)(d:Plane)(X:Fld V)(R:HRot V)(U:Links V):
 microFace δ A l g v d (retag X R) U=microFace δ A l g v d X (rotateLinks δ R U):=by
  unfold microFace;simp_rw [spin_face_retag]
def fieldOf (Y:BField V):Fld V:=fun v=>pin (frames (Y v))
theorem original_local (δ:Axis→V)(A:ℕ)(l g:ℝ)(v:V)(d:Plane)(x:Both V):
 microFace δ A l g v d (fieldOf x.1) x.2=faceIntegral A l (-g) (faceList δ v d x):=by
  unfold microFace faceIntegral
  apply congrArg (observe A l);funext i;rw [ordered_factors];rfl
#print axioms spin_face_retag
#print axioms face_retag
end LQG.Continuum.HanPolar
