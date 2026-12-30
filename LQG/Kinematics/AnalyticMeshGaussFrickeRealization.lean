import LQG.Kinematics.AnalyticMeshGaussFrickeFibers
import LQG.Kinematics.AnalyticMeshRealRoot
/-! Exact real two-loop quotient body, including the collapsed central
fibers. Do not infer realizability of a triple (x,y,z) by simply
checking an algebraic identity on traces of already existing loops. -/
noncomputable section
namespace LQG.Kinematics.PetalOrientation.Spin.Central
open Lean.Grind LQG.Kinematics.AnalyticMesh
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def body (x y z:R):Prop:=0≤4-x*x ∧ 0≤4-y*y ∧ 0≤Fricke.defect x y z
def seen (x y z:R):Prop:=∃p q:Spin R,p.val.tr=x ∧ q.val.tr=y ∧ (p.val.prod q.val).tr=z
def frameBody (a b t:R):Prop:=0≤1-a*a ∧ 0≤1-b*b ∧ (a*b-t)*(a*b-t)≤(1-a*a)*(1-b*b)
theorem convertBody (a b t:R):body (2*a) (2*b) (2*t) ↔frameBody a b t:=by
 dsimp [body,Fricke.defect,frameBody]
 constructor <;> rintro ⟨h,b,d⟩ <;> exact ⟨by grind,by grind,by grind⟩
private theorem nnSq (a:R):0≤a*a:=by have h:=OrderedRing.sq_nonneg (a:=a);grind
private theorem nnVec (p:V R):0≤p.dot p:=by
 have x:=nnSq p.x;have y:=nnSq p.y;have z:=nnSq p.z;dsimp [V.dot];grind
theorem bounded_data (p q:Spin R):body p.val.tr q.val.tr (p.val.prod q.val).tr:=by
 have h:=p.property;have g:=q.property;dsimp only [Q.norm] at h g
 have a:=nnVec p.val.v;have b:=nnVec q.val.v
 have cross:=nnVec (p.val.v.cross q.val.v)
 have d:=Fricke.true_defect p.val q.val p.property q.property
 unfold Fricke.coordD Fricke.normCross at d
 refine ⟨?_,?_,?_⟩
 · dsimp [Q.tr];grind
 · dsimp [Q.tr];grind
 · grind
private theorem root (complete:orderComplete R)(r:R)(pos:0≤r):∃s:R,0≤s ∧ s*s=r:=by
 by_cases zero:r=0
 · exact ⟨0,by grind,by grind⟩
 · obtain ⟨s,sp,e⟩:=field_pos_root complete r (by grind);exact ⟨s,by grind,e⟩
theorem construct (complete:orderComplete R){a b t:R}(h:frameBody a b t):seen (2*a) (2*b) (2*t):=by
 obtain ⟨apos,bpos,fit⟩:=h
 obtain ⟨s,sn,hs⟩:=root complete _ apos
 let d:=a*b-t
 have cap:d*d≤s*s*(1-b*b):=by rw [hs];exact fit
 let p:Spin R:=⟨⟨a,⟨s,0,0⟩⟩,by dsimp [Q.norm,V.dot];grind⟩
 by_cases zero:s=0
 · have n:=nnSq d
   have cap0:d*d=0:=by rw [zero] at cap;grind
   have d0:d=0:=by apply Classical.byContradiction;intro bad;have recip:=Field.mul_inv_cancel bad;grind
   obtain ⟨m,_,sm⟩:=root complete _ bpos
   let q:Spin R:=⟨⟨b,⟨0,m,0⟩⟩,by dsimp [Q.norm,V.dot];grind⟩
   refine ⟨p,q,rfl,rfl,?_⟩;dsimp [p,q,Q.tr,Q.prod,V.dot,d] at *;grind
 · let u:=d*s⁻¹
   have inv:=Field.mul_inv_cancel zero
   have recover:d=s*u:=by dsimp [u];grind
   have sq:0<s*s:=OrderedRing.mul_pos (by grind) (by grind)
   have non:0≤1-b*b-u*u:=by
     apply Classical.byContradiction;intro bad
     have v:=OrderedRing.mul_pos sq (show 0<u*u-(1-b*b) by grind)
     rw [recover] at cap;grind
   obtain ⟨w,_,sw⟩:=root complete _ non
   let q:Spin R:=⟨⟨b,⟨u,w,0⟩⟩,by dsimp [Q.norm,V.dot];grind⟩
   refine ⟨p,q,rfl,rfl,?_⟩;change 2*(a*b-((V.mk s 0 0).dot ⟨u,w,0⟩))=2*t
   dsimp [V.dot,d] at *;grind
theorem exact_image (complete:orderComplete R)(x y z:R):seen x y z ↔body x y z:=by
 constructor
 · rintro ⟨p,q,rfl,rfl,rfl⟩;apply bounded_data
 · intro h
   have iv:2*(2:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have half (a:R):2*((2:R)⁻¹*a)=a:=by grind
   have b:frameBody (2⁻¹*x) (2⁻¹*y) (2⁻¹*z):=(convertBody ..).mp (by simpa [half] using h)
   simpa only [half] using construct complete b
#print axioms exact_image
end LQG.Kinematics.PetalOrientation.Spin.Central
