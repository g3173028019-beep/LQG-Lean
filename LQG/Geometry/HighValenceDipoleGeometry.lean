import LQG.Geometry.HighValenceDipoleMatching
import LQG.Geometry.GeneralGeometricReality
import LQG.Geometry.GaussBell
import LQG.Geometry.ALDegeneracy

namespace LQG.Geometry.HighValenceDipoleGeometry
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.OrientedVertex LQG.Geometry.SpinDual
open LQG.Geometry.GaussBell (epsGroup eps_val epsilon_real)
open LQG.Geometry.VertexAreaGeneral (Side area area_positive area_closed)
open LQG.Geometry.FluxTetrahedron (V)
open LQG.Geometry.HighValenceHaarRank (allProjector)
open LQG.Geometry.HighValenceRealHaar (P_commutes)
open LQG.Geometry.HighValenceDipoleState
open LQG.Geometry.HighValenceDipoleMatching
open LQG.Geometry.VertexGaugeFlow (net)
open LQG.Geometry.GeneralGeometricReality (area_symmetric AL_volume_symmetric)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def allBridge (n:ι→ℕ) := bridge n (fun _=>true)

theorem bridge_net (n:ι→ℕ) : allBridge n=net n epsGroup := by
  ext i j
  simp only [allBridge,bridge,tensor,changeEnd,if_true,convertDual,net,eps_val]

theorem bridge_real (n:ι→ℕ) : cjM (allBridge n)=allBridge n := by
  ext p q
  change starRingEnd ℂ (∏i,Lightlike.SU2.spinMat (n i) epsilon (p i) (q i))=_
  rw [map_prod]
  apply prod_congr rfl
  intro i _
  have h:=spinMat_conj (n i) epsilon
  rw [epsilon_real] at h
  exact congrFun (congrFun h (p i)) (q i)

theorem bridge_trans (n:ι→ℕ) : (allBridge n)ᵀ=(allBridge n)ᴴ := by ext i j;exact (congrFun (congrFun (bridge_real n) j) i).symm

theorem bridge_herm_trans (n:ι→ℕ) : ((allBridge n)ᴴ)ᵀ=allBridge n := by ext i j;exact congrFun (congrFun (bridge_real n) i) j

theorem P_bridgeH (n:ι→ℕ) : allProjector n*(allBridge n)ᴴ=allProjector n := by rw [bridge_net,right_net]

theorem P_bridge (n:ι→ℕ) : allProjector n*allBridge n=allProjector n := by
  have h:=congrArg (fun A:Mat (SpinBasis n)=>A*allBridge n) (P_bridgeH n)
  have hB:(allBridge n)ᴴ*allBridge n=1 := bridge_left _ _
  simpa only [Matrix.mul_assoc,hB,mul_one] using h.symm

theorem even_bell (n:ι→ℕ) (A:Mat (B n)) (hA:Aᴴ=A) (hT:Aᵀ=A) (hclose:∀v,gauss (geomLegs n) v → gauss (geomLegs n) (A*ᵥv)) : A*allProjector n=allProjector n*(orientOp n (fun _=>true) A)ᵀ := by
  have hC:=P_commutes n A hA hclose
  change A*allProjector n=allProjector n*((allBridge n)ᴴ*A*allBridge n)ᵀ
  rw [transpose_mul,transpose_mul,bridge_trans,bridge_herm_trans,hT]
  simp only [←Matrix.mul_assoc,P_bridgeH]
  rw [←hC,Matrix.mul_assoc,P_bridge]

theorem oriented_match (n:ι→ℕ) (f g:Fintype (I n)) (A:Mat (B n)) (hA:Aᴴ=A) (hT:Aᵀ=A) (hclose:∀v,gauss (geomLegs n) v → gauss (geomLegs n) (A*ᵥv)) :
    @Matrix.mulVec (I n) (I n) ℂ _ f (leftInsert n A) (state n)=@Matrix.mulVec (I n) (I n) ℂ _ g (rightInsert n (orientOp n (fun _=>true) A)) (state n) := by
  unfold state
  rw [left_action,right_action,even_bell n A hA hT hclose]

theorem area_match (κ:ℝ) (hκ:0≤κ) (n:ι→ℕ) (sides:ι→Side) (f g:Fintype (I n)) :
    @Matrix.mulVec (I n) (I n) ℂ _ f (leftInsert n (area κ n sides)) (state n)=@Matrix.mulVec (I n) (I n) ℂ _ g (rightInsert n (orientOp n (fun _=>true) (area κ n sides))) (state n) :=
  oriented_match n f g _ (area_positive κ hκ n sides).posSemidef.isHermitian.eq (area_symmetric κ hκ n sides) (area_closed κ n sides)

variable {η:Type} [Fintype η] [LinearOrder η]

theorem AL_volume_match (κ:ℝ) (n:η→ℕ) (T:η→V) (f g:Fintype (I n)) :
    @Matrix.mulVec (I n) (I n) ℂ _ f (leftInsert n (Vop κ n T)) (state n)=@Matrix.mulVec (I n) (I n) ℂ _ g (rightInsert n (orientOp n (fun _=>true) (Vop κ n T))) (state n) :=
  oriented_match n f g _ (V_positive κ n T).posSemidef.isHermitian.eq (AL_volume_symmetric κ n T) (V_closed κ n T)

theorem signed_bell (n:η→ℕ) (T:η→V) : allProjector n*(orientOp n (fun _=>true) (actualQ n T))ᵀ=-(actualQ n T*allProjector n) := by
  let Q:=actualQ n T
  have hC:Q*allProjector n=allProjector n*Q := P_commutes n Q (actual_herm n T) (actual_preserves_gauss n T)
  have hT:Qᵀ=-Q := LQG.Geometry.ALDegeneracy.transpose_negative Q (actual_herm n T) (actual_imaginary n T)
  change allProjector n*((allBridge n)ᴴ*Q*allBridge n)ᵀ=-(Q*allProjector n)
  rw [transpose_mul,transpose_mul,bridge_trans,bridge_herm_trans,hT]
  simp only [←Matrix.mul_assoc,P_bridgeH,mul_neg,neg_mul]
  rw [←hC,Matrix.mul_assoc,P_bridge]

theorem opposite_signed_volume (n:η→ℕ) (T:η→V) (f g:Fintype (I n)) :
    @Matrix.mulVec (I n) (I n) ℂ _ g (rightInsert n (orientOp n (fun _=>true) (actualQ n T))) (state n)= -(@Matrix.mulVec (I n) (I n) ℂ _ f (leftInsert n (actualQ n T)) (state n)) := by
  unfold state
  rw [left_action,right_action,signed_bell]
  rfl

#print axioms area_match
#print axioms AL_volume_match
#print axioms opposite_signed_volume
end
end LQG.Geometry.HighValenceDipoleGeometry
