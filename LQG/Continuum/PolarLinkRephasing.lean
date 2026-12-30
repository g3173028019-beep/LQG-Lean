import LQG.Continuum.HanPolarPlaquette
/-! Compact rotation bookkeeping for actual periodic links. Four rotations
on one square come from four shared link variables; incoming/outgoing half
rotations change each by a legitimate edgewise Haar reparametrization. -/
noncomputable section
open MeasureTheory Matrix
namespace LQG.Continuum.HanPolar
open LQG.SpinFoam.Magnetic
open CubeStar PolarHaar LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Edge
variable {V:Type*}[AddCommGroup V]
abbrev HRot (V:Type*):=V→Half→SU2
def move : Fin 4→Fin 4:=![1,2,3,0]
def rIn (δ:Axis→V)(R:HRot V)(v:V)(d:Plane)(k:Fin 4):SU2:=R (v+siteStep δ d k) (corner d k).1
def rOut (δ:Axis→V)(R:HRot V)(v:V)(d:Plane)(k:Fin 4):SU2:=R (v+siteStep δ d k) (corner d k).2
def rotateLinks (δ:Axis→V)(R:HRot V)(U:Links V):Links V:=fun e=>
 R e.1 (half e.2 false)*U e*(R (e.1+δ e.2) (half e.2 true))⁻¹
theorem shared_link_rephasing (δ:Axis→V)(R:HRot V)(v:V)(d:Plane)(U:Links V)(k:Fin 4):
 brot δ v d k (rotateLinks δ R U)=rOut δ R v d k*brot δ v d k U*(rIn δ R v d (move k))⁻¹:=by
  fin_cases k <;> simp [brot,rOut,rIn,move,rotateLinks,corner,siteStep,add_assoc,add_comm,add_left_comm,mul_assoc]
theorem linklaw [Fintype V](δ:Axis→V)(R:HRot V):
 MeasurePreserving (rotateLinks δ R) (graphHaar (V×Axis)) (graphHaar (V×Axis)):=by
  exact measurePreserving_pi (fun _:V×Axis=>H) (fun _:V×Axis=>H)
    (fun e=>edge_gauge_haar (R e.1 (half e.2 false)) (R (e.1+δ e.2) (half e.2 true)))
theorem D_cancel (n:ℕ)(u:SU2):Spin.D n u*Spin.D n u⁻¹=1:=by rw [←Spin.Dmul,mul_inv_cancel,D_one]
def ringWord {n:ℕ}(b:Fin 4→Matrix (MagIx n) (MagIx n) ℂ):Matrix (MagIx n) (MagIx n) ℂ:=b 0*(b 1*(b 2*b 3))
theorem strip (n:ℕ)(u:SU2)(A B:Matrix (MagIx n) (MagIx n) ℂ):
 A*(Spin.D n u*(Spin.D n u⁻¹*B))=A*B:=by rw [←Matrix.mul_assoc (Spin.D n u),D_cancel,one_mul]
theorem contractAt (n:ℕ)(u v w:SU2)(A B:Matrix (MagIx n) (MagIx n) ℂ):
 (Spin.D n u⁻¹*A*Spin.D n v)*(Spin.D n v⁻¹*B*Spin.D n w)=Spin.D n u⁻¹*(A*B)*Spin.D n w:=by
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (Spin.D n v) (Spin.D n v⁻¹),D_cancel,one_mul]
theorem trace_rephase (n:ℕ)(b:Fin 4→Matrix (MagIx n) (MagIx n) ℂ)(s:Fin 4→SU2):
 (ringWord (fun k=>Spin.D n (s k)⁻¹*b k*Spin.D n (s (move k)))).trace=(ringWord b).trace:=by
  have eq:(ringWord (fun k=>Spin.D n (s k)⁻¹*b k*Spin.D n (s (move k))))=
   Spin.D n (s 0)⁻¹*ringWord b*Spin.D n (s 0):=by
    simp only [ringWord,show move 0=1 by rfl,show move 1=2 by rfl,show move 2=3 by rfl,show move 3=0 by rfl]
    rw [contractAt,contractAt,contractAt]
  rw [eq,Matrix.trace_mul_comm (Spin.D n (s 0)⁻¹*ringWord b),←Matrix.mul_assoc,D_cancel,one_mul]
#print axioms shared_link_rephasing
#print axioms trace_rephase
#print axioms linklaw
end LQG.Continuum.HanPolar
