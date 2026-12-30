import LQG.Continuum.HanFullFluxSelection
/-! Bianchi for the measured center of the actual compact plaquettes on
any finite abelian translation lattice, in particular for one or two
temporal cells and even spatial periods. Positive cycles may coincide. -/
noncomputable section
open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace LQG.Continuum.RectFlux
open CubeStar HanPolar Pocket LQG.Kinematics.Graph
variable {V:Type*}[AddCommGroup V]
def face (δ:Axis→V)(U:Links V)(x:V)(i j:Axis):SU2:=
 Cube.square (U (x,i)) (U (x+δ i,j)) (U (x,j)) (U (x+δ j,i))
def bit (δ:Axis→V)(U:Links V)(x:V)(i j:Axis):ZMod 2:=Cube.bitCount (Cube.negative (face δ U x i j))
def shift (δ:Axis→V)(v:Cube.Site):V:=∑i,v i • δ i
theorem shift_axis (δ:Axis→V)(v:Cube.Site)(i:Axis):shift δ (v+Cube.axis i)=shift δ v+δ i:=by
  classical
  simp [shift,Cube.axis,Pi.single_apply,add_zsmul,Finset.sum_add_distrib,ite_smul]
theorem positive_orientation (δ:Axis→V)(U:Links V)(v:V)(d:Plane):
 face δ U v (firstAxis d) (secondAxis d)=squareHol δ v d U:=by
  simp [face,Cube.square,squareHol,brot,_root_.mul_inv_rev,mul_assoc]
theorem oriented_plane (i j:Axis)(h:i<j):∃d:Plane,firstAxis d=i ∧ secondAxis d=j:=by decide +revert
private theorem oriented_center [Fintype V](δ:Axis→V){U:Links V}(c:U∈Pocket.centeredLinks δ)(v:V)(i j:Axis):
 ∃b:Bool,face δ U v i j=centerTag b:=by
  have asc(a b:Axis)(h:a<b):∃z:Bool,face δ U v a b=centerTag z:=by
    obtain ⟨d,rfl,rfl⟩:=oriented_plane a b h;rw [positive_orientation]
    rcases c v d with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact asc i j h
  · exact ⟨false,by simp [face,Cube.square,centerTag]⟩
  · obtain ⟨b,B⟩:=asc j i h;refine ⟨b,?_⟩
    calc face δ U v i j=(face δ U v j i)⁻¹:=by simp [face,Cube.square]
         _=centerTag b:=by rw [B,center_inv]
def pull (δ:Axis→V)(U:Links V)(v:V):Cube.GaugeField:=fun x i=>U (v+shift δ x,i)
theorem pull_square (δ:Axis→V)(U:Links V)(v:V)(x:Cube.Site)(i j:Axis):
 Cube.squareAt (pull δ U v) x i j=face δ U (v+shift δ x) i j:=by
  simp only [Cube.squareAt,pull,shift_axis,face,add_assoc]
theorem closed [Fintype V](δ:Axis→V){U:Links V}(c:U∈Pocket.centeredLinks δ)(v:V)(i j k:Axis):
 (bit δ U (v+δ i) j k+bit δ U v j k)+(bit δ U (v+δ j) i k+bit δ U v i k)+
 (bit δ U (v+δ k) i j+bit δ U v i j)=0:=by
  let W:=pull δ U v
  have thin(x:Cube.Site)(a b:Axis):Cube.opdist (Cube.squareAt W x a b) (Cube.center (Cube.negative (Cube.squareAt W x a b)))<1/3:=by
    change Cube.opdist (Cube.squareAt (pull δ U v) x a b) _<_
    simp only [W,pull_square]
    obtain ⟨z,h⟩:=oriented_center δ c (v+shift δ x) a b;rw [h]
    cases z <;> norm_num [Cube.opdist,Cube.center,Cube.negative,centerTag,MatrixClass.su2HalfTr,Lightlike.SU2.negOne_coe]
  have H:=Cube.vortex_sheet_closed W thin 0 i j k
  have a(x:Cube.Site)(a b:Axis):Cube.flux W x a b=bit δ U (v+shift δ x) a b:=by simp only [W,Cube.flux,bit,pull_square]
  have zero:shift δ (0:Cube.Site)=0:=by simp [shift]
  have generator(a:Axis):shift δ (Cube.axis a)=δ a:=by simpa only [zero_add,zero] using shift_axis δ 0 a
  simpa only [Cube.d2,a,zero,zero_add,add_zero,generator,add_assoc] using H
#print axioms closed
end LQG.Continuum.RectFlux
