import LQG.Geometry.CoherentGraspTransition
import LQG.Geometry.GaussBell

namespace LQG.Geometry.CoherentProjectedIntegral
noncomputable section
open Matrix Finset MeasureTheory
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GaussBell (P P_range P_fixes)
open LQG.Geometry.BianchiLength (grasp_commutes)
open LQG.Geometry.CoherentGraspTransition
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra

theorem Q_herm (n:ℕ) : (Q n)ᴴ=Q n := by
  exact grasp_hermitian _ _ (by unfold distinct; decide) (legs_herm _) (legs_commute _)

theorem Q_closed (n:ℕ) (v:SpinBasis (pairedSpins n n)→ℂ) (hv:gauss (geomLegs (pairedSpins n n)) v) :
    gauss (geomLegs (pairedSpins n n)) (Q n*ᵥv) := by
  intro a
  have h := grasp_commutes (pairedSpins n n) (0,1,2) a
  change Commute (Q n) (∑i,geomLegs (pairedSpins n n) i a) at h
  rw [mulVec_mulVec,←h.eq,←mulVec_mulVec,hv a,mulVec_zero]

theorem pair_integral (s:Spins) (u v:Ix s→ℂ) :
    star u ⬝ᵥ(edgeProjector s*ᵥv)=∫g:SU2,star u ⬝ᵥ(action s g*ᵥv) ∂H := by
  change (∑ p:Ix s,star (u p)*(∑ q:Ix s,(∫ g:SU2,action s g p q ∂H)*v q))=
    ∫ g:SU2,∑ p:Ix s,star (u p)*(∑ q:Ix s,action s g p q*v q) ∂H
  simp only [Finset.mul_sum]
  have hc (p q:Ix s) : Integrable (fun g:SU2=>star (u p)*(action s g p q*v q)) H :=
    (continuous_const.mul ((action_cont s p q).mul continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum (f:=fun p g=>∑ q:Ix s,star (u p)*(action s g p q*v q)) univ
    (fun p _=>integrable_finsetSum _ (fun q _=>hc p q))]
  apply sum_congr rfl
  intro p _
  rw [integral_finsetSum (f:=fun q g=>star (u p)*(action s g p q*v q)) univ (fun q _=>hc p q)]
  simp only [integral_const_mul,integral_mul_const]

def measured (n:ℕ) : ℂ := star (packet (pairedSpins n n) dirs) ⬝ᵥ(Q n*ᵥpacket (pairedSpins n n) dirs)

theorem measured_one_projector (n:ℕ) : measured n=star (coherentBasis (pairedSpins n n) dirs) ⬝ᵥ(Q n*ᵥpacket (pairedSpins n n) dirs) := by
  let s:=pairedSpins n n
  let u:=coherentBasis s dirs
  have hfix : P s*ᵥ(Q n*ᵥ(P s*ᵥu))=Q n*ᵥ(P s*ᵥu) := P_fixes s _ (Q_closed n _ (P_range s u))
  have hH : (P s)ᴴ=P s := LQG.SpinFoam.Edge.selfAdjoint s
  change star (P s*ᵥu) ⬝ᵥ(Q n*ᵥ(P s*ᵥu))=star u ⬝ᵥ(Q n*ᵥ(P s*ᵥu))
  rw [star_mulVec,←dotProduct_mulVec,hH,hfix]

theorem projected_grasp_integral (n:ℕ) :
    measured (n+1)=(n+1:ℂ)^3*(∫g:SU2,coeff g*kernel (pairedSpins n n) dirs g ∂H) := by
  let s:=pairedSpins (n+1) (n+1)
  let u:=coherentBasis s dirs
  rw [measured_one_projector]
  change star u ⬝ᵥ(Q (n+1)*ᵥ(edgeProjector s*ᵥu))=_
  calc
    _ = star (Q (n+1)*ᵥu) ⬝ᵥ(edgeProjector s*ᵥu) := by rw [star_mulVec,←dotProduct_mulVec,Q_herm]
    _ = ∫g:SU2,star (Q (n+1)*ᵥu) ⬝ᵥ(action s g*ᵥu) ∂H := pair_integral s _ _
    _ = ∫g:SU2,(n+1:ℂ)^3*(coeff g*kernel (pairedSpins n n) dirs g) ∂H := by
      apply integral_congr_ae
      filter_upwards [] with g
      rw [star_mulVec,←dotProduct_mulVec,Q_herm,show action s g*ᵥu=coherentBasis s (fun i=>g*dirs i) from action_coherent s dirs g]
      exact (insert_grasp n g).trans (by ring)
    _ = _ := integral_const_mul _ _

#print axioms Q_closed
#print axioms measured_one_projector
#print axioms projected_grasp_integral
end
end LQG.Geometry.CoherentProjectedIntegral
