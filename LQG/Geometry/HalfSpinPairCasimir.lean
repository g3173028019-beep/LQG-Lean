import LQG.Geometry.PhysicalGraspCasimir
import LQG.Geometry.HalfSpinActual

namespace LQG.Geometry.HalfSpinPairCasimir
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp (Axis K4 C₁₂ cas_as_swap sigmaHalf signZ)
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.GeneralGraspCasimir
open LQG.Geometry.PhysicalGraspCasimir LQG.Geometry.HalfSpinActual

theorem pair_dot_exact (f:K4) (s:B) :
    (dot (geomLegs n 0) (geomLegs n 1)*ᵥtoState f) s=
      (1/2:ℂ)*f (bOf (s 1)) (bOf (s 0)) (bOf (s 2)) (bOf (s 3))-
      (1/4:ℂ)*f (bOf (s 0)) (bOf (s 1)) (bOf (s 2)) (bOf (s 3)) := by
  simp only [dot,add_mulVec,Pi.add_apply,←mulVec_mulVec,actual_J_action]
  rcases fin2_cases (s 0) with h0|h0 <;>rcases fin2_cases (s 1) with h1|h1 <;>
    simp [toState,sigmaHalf,bOf,iOf,signZ,h0,h1,Function.update_apply] <;>
    ring_nf <;>norm_num [Complex.I_sq] <;>ring

theorem pair_cas_exact (f:K4) : pairCas (geomLegs n 0) (geomLegs n 1)*ᵥtoState f=toState (C₁₂ f) := by
  rw [pair_decompose _ _ (fun a=>legs_commute n 0 1 (by decide) a a),geom_leg_casimir,geom_leg_casimir]
  simp only [add_mulVec,smul_mulVec,one_mulVec]
  funext s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pair_dot_exact,C₁₂,toState,cas_as_swap]
  norm_num [spinCoeff,HalfSpinActual.n]
  <;>ring

#print axioms pair_dot_exact
#print axioms pair_cas_exact
end
end LQG.Geometry.HalfSpinPairCasimir
