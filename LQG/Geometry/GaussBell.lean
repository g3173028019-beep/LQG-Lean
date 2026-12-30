import LQG.Geometry.LengthReality
import LQG.Geometry.OrientedVertex
import LQG.Canonical.CoarseTetraFlux
import LQG.SpinFoam.TetraHaarEdge

namespace LQG.Geometry.GaussBell
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.OrientedVertex LQG.Geometry.VertexGaugeFlow LQG.Geometry.SpinDual
open LQG.SpinFoam.Edge
open LQG.Geometry.LengthReality
open LQG.Geometry.BianchiLength (length length_gauss length_nonneg)

def P (n:Spins) : Mat (SpinBasis n) := edgeProjector n

theorem action_net (n:Spins) (g:Lightlike.SU2) : action n g=net n g := rfl

theorem left_net (n:Spins) (g:Lightlike.SU2) : net n g*P n=P n := action_projector n g

theorem right_net (n:Spins) (g:Lightlike.SU2) : P n*(net n g)ᴴ=P n := by
  have h:=congrArg Matrix.conjTranspose (left_net n g)
  have hh : (P n)ᴴ=P n := LQG.SpinFoam.Edge.selfAdjoint n
  simpa only [conjTranspose_mul,hh] using h

theorem P_range (n:Spins) (v:SpinBasis n→ℂ) : gauss (geomLegs n) (P n*ᵥv) := by
  apply (group_gauss_iff n _).mp
  intro g
  rw [mulVec_mulVec,left_net]

theorem P_fixes (n:Spins) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) : P n*ᵥv=v :=
  (invariant_iff n v).mpr ((group_gauss_iff n v).mpr hv)

theorem P_commutes (n:Spins) (A:Mat (SpinBasis n)) (hA:Aᴴ=A)
    (hclose:∀ v,gauss (geomLegs n) v → gauss (geomLegs n) (A*ᵥv)) : A*P n=P n*A := by
  have h : P n*A*P n=A*P n := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [←mulVec_mulVec]
    exact P_fixes n _ (hclose _ (P_range n v))
  have hh : (P n)ᴴ=P n := LQG.SpinFoam.Edge.selfAdjoint n
  have ht := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul,hh,hA,←Matrix.mul_assoc] at ht
  exact h.symm.trans ht

def epsGroup : Lightlike.SU2 := LQG.Continuum.MatrixClass.su2OfColumn 0 (-1) (by norm_num)

theorem eps_val : epsGroup.val=epsilon := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [epsGroup,LQG.Continuum.MatrixClass.su2OfColumn,epsilon]

def allBridge (n:Spins) := bridge n (fun _=>true)

theorem bridge_net (n:Spins) : allBridge n=net n epsGroup := by
  ext i j
  simp only [allBridge,bridge,tensor,changeEnd,if_true,convertDual,net,eps_val]

theorem epsilon_real : epsilon.map (starRingEnd ℂ)=epsilon := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [epsilon,Matrix.map_apply]

theorem bridge_real (n:Spins) : cjM (allBridge n)=allBridge n := by
  ext p q
  change starRingEnd ℂ (∏ i,Lightlike.SU2.spinMat (n i) epsilon (p i) (q i))=_
  rw [map_prod]
  apply prod_congr rfl
  intro i _
  have hh:=spinMat_conj (n i) epsilon
  rw [epsilon_real] at hh
  exact congrFun (congrFun hh (p i)) (q i)

theorem bridge_trans (n:Spins) : (allBridge n)ᵀ=(allBridge n)ᴴ := by
  ext i j
  exact (congrFun (congrFun (bridge_real n) j) i).symm

theorem bridge_herm_trans (n:Spins) : ((allBridge n)ᴴ)ᵀ=allBridge n := by
  ext i j
  exact congrFun (congrFun (bridge_real n) i) j

theorem P_bridgeH (n:Spins) : P n*(allBridge n)ᴴ=P n := by rw [bridge_net,right_net]

theorem P_bridge (n:Spins) : P n*allBridge n=P n := by
  have h:=congrArg (fun A:Mat (SpinBasis n)=>A*allBridge n) (P_bridgeH n)
  have hB : (allBridge n)ᴴ*allBridge n=1 := bridge_left _ _
  simpa only [Matrix.mul_assoc,hB,mul_one] using h.symm

/-- Actual tensor coefficient P is invariant under independent group actions
 on the two dipole nodes, one outgoing and one incoming. -/
theorem group_bell (n:Spins) (g h:Lightlike.SU2) :
    net n g*P n*(cjM (net n h))ᵀ=P n := by
  rw [left_net]
  change P n*(net n h)ᴴ=P n
  exact right_net n h

/-- All genuine Bianchi length observables are matched by the same Haar
 intertwiner tensor, even though their individual pair choices do not commute. -/
theorem length_bell (κ:ℝ) (n:Spins) (i j:Fin 4) (hij:i≠j) :
    length κ n i j*P n=P n*(orientOp n (fun _=>true) (length κ n i j))ᵀ := by
  let A := length κ n i j
  have hA : Aᴴ=A := by simpa using (length_nonneg κ n i j).isHermitian.eq
  have hT : Aᵀ=A := length_symmetric κ n i j hij
  have hC : A*P n=P n*A := P_commutes n A hA (fun w hw=>length_gauss κ n i j hij w hw)
  change A*P n=P n*((allBridge n)ᴴ*A*allBridge n)ᵀ
  rw [transpose_mul,transpose_mul,bridge_trans,bridge_herm_trans,hT]
  simp only [←Matrix.mul_assoc,P_bridgeH]
  rw [←hC,Matrix.mul_assoc,P_bridge]

theorem half_nonzero : P LQG.Geometry.HalfSpinActual.n ≠0 := by
  let n:=LQG.Geometry.HalfSpinActual.n
  let w:=LQG.Canonical.CoarseTetra.Tt
  have hw : gauss (geomLegs n) w := LQG.Canonical.CoarseTetra.physical.2
  intro h
  have hs := P_fixes n w hw
  change P n=0 at h
  rw [h,zero_mulVec] at hs
  exact LQG.Canonical.CoarseTetra.retained_nonzero hs.symm

#print axioms P_commutes
#print axioms group_bell
#print axioms length_bell
#print axioms half_nonzero
end
end LQG.Geometry.GaussBell
