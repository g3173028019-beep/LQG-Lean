import LQG.Continuum.EPRLNativeGeometricReadoutJet
import LQG.Continuum.EPRLNativeAreaDifferential

namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeNodeClosure
open Matrix
open scoped BigOperators Matrix Topology
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

def wedge2 {R:Type*} [CommRing R] (u v:Fin 4→R) (i j:Fin 4):R :=
  u i*v j-u j*v i
def dualWedge {R:Type*} [CommRing R] (u v:Fin 4→R):Matrix (Fin 4) (Fin 4) R :=
  let p:=wedge2 u v
  !![0,p 2 3,-p 1 3,p 1 2;
    -p 2 3,0,p 0 3,-p 0 2;
    p 1 3,-p 0 3,0,p 0 1;
    -p 1 2,p 0 2,-p 0 1,0]

def primalGram (u v:Vec):ℝ :=
  let diag:Fin 4→ℝ:=![-1/4,256/81,256/81,256/81]
  (∑ i,diag i*u i*u i)*(∑ i,diag i*v i*v i)-(∑ i,diag i*u i*v i)^2

/-- Hodge-complement norm is the actual spacelike triangle Gram
with the calibrated (46656)² factor and area convention 1/4. -/
theorem complementary_area_norm (u v:Vec):
    bivGram (dualWedge u v) (dualWedge u v)=(46656:ℝ)^2*primalGram u v/4 := by
  simp [bivGram,dualWedge,wedge2,primalGram,covWeight,Fin.sum_univ_four]
  ring

def tangentForm (A:Matrix (Fin 4) (Fin 4) ℝ) (B:Matrix (Fin 4) (Fin 4) ℝ) (i j:Fin 4):ℝ :=
  A.trace*B i j-∑ k:Fin 4,A k i*B k j-∑ k:Fin 4,A k j*B i k

/-- The differential of the complementary exterior minor is exactly
the determinant factor plus the contragredient two-normal variation. -/
theorem dualWedge_tangent (A:Matrix (Fin 4) (Fin 4) ℝ) (u v:Vec) (i j:Fin 4):
    dualWedge (A*ᵥu) v i j+dualWedge u (A*ᵥv) i j=tangentForm A (dualWedge u v) i j := by
  fin_cases i <;> fin_cases j <;> simp [dualWedge,wedge2,tangentForm,Matrix.trace,Matrix.mulVec,
    dotProduct,Fin.sum_univ_four] <;> ring

def pointI (p:Point):Fin 4→Int := ![p.a,p.b,p.c,p.d]
def basepoint (e:Face) : Nat := (remainder e.val.1.val e.val.2.val)[0]!
def legpoint (e:Face) : Nat := (remainder e.val.1.val e.val.2.val)[1]!
def legpoint' (e:Face) : Nat := (remainder e.val.1.val e.val.2.val)[2]!
def triU_I (f:Flag) (e:Face) : Fin 4→Int :=
  pointI (psub (pointChartI f.vs[legpoint e]!) (pointChartI f.vs[basepoint e]!))
def triV_I (f:Flag) (e:Face) : Fin 4→Int :=
  pointI (psub (pointChartI f.vs[legpoint' e]!) (pointChartI f.vs[basepoint e]!))
def normalI (f:Flag) (a:Tet):Fin 4→Int := pointI (baryI f.order a.val)
def wCheck (f:Flag) (e:Face) (s:Int):Bool :=
  (List.finRange 4).all fun i=>(List.finRange 4).all fun j=>
    decide (wedge2 (normalI f e.val.1) (normalI f e.val.2) i j=s*dualWedge (triU_I f e) (triV_I f e) i j)
def actualE (a b:Nat) (h:a<5) (h':b<5) (hab:a<b):Face :=
  ⟨(⟨a,h⟩,⟨b,h'⟩),hab⟩
def finiteFaces : List Face :=
  [actualE 0 1 (by decide) (by decide) (by decide),actualE 0 2 (by decide) (by decide) (by decide),
   actualE 0 3 (by decide) (by decide) (by decide),actualE 0 4 (by decide) (by decide) (by decide),
   actualE 1 2 (by decide) (by decide) (by decide),actualE 1 3 (by decide) (by decide) (by decide),
   actualE 1 4 (by decide) (by decide) (by decide),actualE 2 3 (by decide) (by decide) (by decide),
   actualE 2 4 (by decide) (by decide) (by decide),actualE 3 4 (by decide) (by decide) (by decide)]
theorem actual_face_list (e:Face):e∈finiteFaces := by
  have H:∀ e:Face,e∈finiteFaces := by decide +kernel
  exact H e
theorem actual_complement_certificate :
    nativeFlags.all (fun f=>finiteFaces.all fun e=>wCheck f e 1 || wCheck f e (-1))=true := by decide +kernel
theorem tri_point_bounds (e:Face):
    basepoint e<5 ∧ legpoint e<5 ∧ legpoint' e<5 := by
  have H : ∀ e:Face,basepoint e<5 ∧ legpoint e<5 ∧ legpoint' e<5 := by decide +kernel
  exact H e
def triBase (e:Face):Fin 5:=⟨basepoint e,(tri_point_bounds e).1⟩
def triLeg (e:Face):Fin 5:=⟨legpoint e,(tri_point_bounds e).2.1⟩
def triLeg' (e:Face):Fin 5:=⟨legpoint' e,(tri_point_bounds e).2.2⟩
def triU (f:Flag) (e:Face):Vec:=edgeVector f (triLeg e)-edgeVector f (triBase e)
def triV (f:Flag) (e:Face):Vec:=edgeVector f (triLeg' e)-edgeVector f (triBase e)

theorem pointI_cast (p:Point) (i:Fin 4):
    (pointI p i:ℝ)=EPRLNativeMetricDifferential.castPoint p i := by fin_cases i <;> rfl
theorem normalI_cast (f:Flag) (a:Tet) (i:Fin 4):(normalI f a i:ℝ)=covector f a i := by
  exact pointI_cast _ _
theorem edge_diff_point (f:Flag) (a b:Fin 5) (i:Fin 4):
    (pointI (psub (pointChartI f.vs[a.val]!) (pointChartI f.vs[b.val]!)) i:ℝ)=
      edgeVector f a i-edgeVector f b i := by
  fin_cases i <;> simp [edgeVector,pointI,EPRLNativeMetricDifferential.castPoint,psub] <;> ring
theorem triU_cast (f:Flag) (e:Face) (i:Fin 4):(triU_I f e i:ℝ)=triU f e i := by
  exact edge_diff_point f (triLeg e) (triBase e) i
theorem triV_cast (f:Flag) (e:Face) (i:Fin 4):(triV_I f e i:ℝ)=triV f e i := by
  exact edge_diff_point f (triLeg' e) (triBase e) i

theorem actual_reference_complement (f:Flag) (hf:f∈nativeFlags) (e:Face):
    ∃ s:ℝ,s^2=1 ∧ ∀ i j,wedgeEntry (covector f e.val.1) (covector f e.val.2) i j=
      s*dualWedge (triU f e) (triV f e) i j := by
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp actual_complement_certificate f hf)
    e (actual_face_list e)
  have hc (s:Int) (h:wCheck f e s=true) (i j:Fin 4):
      wedge2 (normalI f e.val.1) (normalI f e.val.2) i j=s*dualWedge (triU_I f e) (triV_I f e) i j :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp))
  have cast (s:Int) (h:wCheck f e s=true) (i j:Fin 4):
      wedgeEntry (covector f e.val.1) (covector f e.val.2) i j=
        (s:ℝ)*dualWedge (triU f e) (triV f e) i j := by
    have H:=congrArg (fun x:Int=>(x:ℝ)) (hc s h i j)
    fin_cases i <;> fin_cases j <;> simp [dualWedge,wedge2,wedgeEntry] at H ⊢ <;>
      push_cast at H <;> simpa only [normalI_cast,triU_cast,triV_cast] using H
  rcases Bool.or_eq_true_iff.mp hh with h|h
  · exact ⟨1,by norm_num,by simpa using cast 1 h⟩
  · exact ⟨-1,by norm_num,by simpa using cast (-1) h⟩

#print axioms complementary_area_norm
#print axioms dualWedge_tangent
#print axioms actual_reference_complement
end
end LQG.Continuum.EPRLNativeFluxGramReadout
