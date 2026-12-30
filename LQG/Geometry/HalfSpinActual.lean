import LQG.Geometry.FundamentalSpinBridge
import LQG.Geometry.SingletKernel
import LQG.Geometry.ActualAL

namespace LQG.Geometry.HalfSpinActual
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp LQG.Geometry.TetraGrasp
open LQG.Geometry.SingletKernel LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.FundamentalSpinBridge
open LQG.Geometry.SpinParity (index)
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.Geometry.FiniteLegLift (action)

abbrev n : Fin 4→ℕ := fun _=>1
abbrev B := Fin 4→Fin 2
def bOf (i:Fin 2):Bool := decide (i=0)
def iOf (b:Bool):Fin 2 := if b then 0 else 1
@[simp] theorem bOf_iOf (b:Bool) : bOf (iOf b)=b := by cases b <;> decide

theorem fin2_cases (k:Fin 2) : k=0 ∨ k=1 := by
  have h : ∀ s:Fin 2, s=0 ∨ s=1 := by decide
  exact h k

def toState (f:K4) : B→ℂ := fun s=>f (bOf (s 0)) (bOf (s 1)) (bOf (s 2)) (bOf (s 3))

theorem actual_J_action (a:Axis) (i:Fin 4) (w:B→ℂ) (s:B) :
    (geomLegs n i a*ᵥw) s = (sigmaHalf a (bOf (s i))).1*
      w (Function.update s i (iOf (sigmaHalf a (bOf (s i))).2)) := by
  change (LQG.Geometry.FiniteLegLift.place (fun _ : Fin 4=>Fin 2) i (LQG.Geometry.SpinParity.localSpin 1 a)*ᵥw) s=_
  rw [action,real_fundamental_spin]
  change (∑ c:Fin 2,half (index a) (s i) c*w (Function.update s i c))=_
  cases a <;> rcases fin2_cases (s i) with h|h <;>
    simp [Fin.sum_univ_two,h,half,index,sigmaHalf,bOf,iOf,signZ]

theorem actual_gauss (f:K4) (hf:Closed f) : gauss (geomLegs n) (toState f) := by
  intro a
  funext s
  have hp:=hf.p (bOf (s 0)) (bOf (s 1)) (bOf (s 2)) (bOf (s 3))
  have hm:=hf.m (bOf (s 0)) (bOf (s 1)) (bOf (s 2)) (bOf (s 3))
  have hz:=hf.z (bOf (s 0)) (bOf (s 1)) (bOf (s 2)) (bOf (s 3))
  have hU : (univ:Finset (Fin 4))={0,1,2,3} := by decide
  rw [Matrix.sum_mulVec,hU]
  simp only [Finset.sum_insert (by decide : (0:Fin 4)∉({1,2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),sum_singleton,Pi.add_apply,actual_J_action]
  cases a
  · rcases fin2_cases (s 0) with h0|h0 <;>rcases fin2_cases (s 1) with h1|h1 <;>rcases fin2_cases (s 2) with h2|h2 <;>rcases fin2_cases (s 3) with h3|h3 <;>
      simp [P,M,toState,sigmaHalf,bOf,iOf,signZ,h0,h1,h2,h3,Function.update_apply] at hp hm ⊢ <;>
      first | linear_combination (1/2:ℂ)*hp+(1/2:ℂ)*hm | linear_combination (1/2:ℂ)*hp | linear_combination (1/2:ℂ)*hm | ring
  · rcases fin2_cases (s 0) with h0|h0 <;>rcases fin2_cases (s 1) with h1|h1 <;>rcases fin2_cases (s 2) with h2|h2 <;>rcases fin2_cases (s 3) with h3|h3 <;>
      simp [P,M,toState,sigmaHalf,bOf,iOf,signZ,h0,h1,h2,h3,Function.update_apply] at hp hm ⊢ <;>
      first | linear_combination -(Complex.I/2)*hp+(Complex.I/2)*hm | linear_combination -(Complex.I/2)*hp | linear_combination (Complex.I/2)*hm | ring
  · rcases fin2_cases (s 0) with h0|h0 <;>rcases fin2_cases (s 1) with h1|h1 <;>rcases fin2_cases (s 2) with h2|h2 <;>rcases fin2_cases (s 3) with h3|h3 <;>
      simp [toState,sigmaHalf,bOf,iOf,signZ,h0,h1,h2,h3,Function.update_apply] at hz ⊢ <;>
      first | (norm_num at hz; simp [hz]) | linear_combination (1/2:ℂ)*hz

theorem xyz_exact (a b c:Axis) (f:K4) (s:B) :
    ((geomLegs n 0 a*geomLegs n 1 b*geomLegs n 2 c)*ᵥtoState f) s =
       xyz a b c f (bOf (s 0)) (bOf (s 1)) (bOf (s 2)) (bOf (s 3)) := by
  simp only [←mulVec_mulVec,actual_J_action]
  simp [xyz,toState,Function.update_self,Function.update_of_ne (by decide : (0:Fin 4)≠1),
    Function.update_of_ne (by decide : (1:Fin 4)≠0),
    Function.update_of_ne (by decide : (2:Fin 4)≠0),
    Function.update_of_ne (by decide : (2:Fin 4)≠1),
    Function.update_of_ne (by decide : (3:Fin 4)≠0),
    Function.update_of_ne (by decide : (3:Fin 4)≠1),
    Function.update_of_ne (by decide : (3:Fin 4)≠2),
    Function.update_of_ne (by decide : (1:Fin 4)≠2),
    Function.update_of_ne (by decide : (0:Fin 4)≠2)] <;> ring

theorem actual_triple_exact (f:K4) :
    grasp (geomLegs n) (0,1,2)*ᵥtoState f=toState (triple f) := by
  funext s
  simp [grasp,add_mulVec,sub_mulVec,xyz_exact,toState,triple]

def eigenstate (t:ℂ) := toState (sample (oriented t))

theorem eigenstate_gauss (t:ℂ) : gauss (geomLegs n) (eigenstate t) :=
  actual_gauss _ (pair_closed _ _)

theorem eigenstate_nonzero (t:ℂ) : eigenstate t≠0 := by
  intro h
  have hh := congrFun h (![(0:Fin 2),0,1,1]:(Fin 4→Fin 2))
  simpa [eigenstate,toState,sample,oriented,pair,eps,basis,bOf,Complex.I_ne_zero] using hh

theorem eigenstate_grasp (r:ℝ) (hr:r^2=3) :
    grasp (geomLegs n) (0,1,2)*ᵥeigenstate (r:ℂ)=((r/4:ℝ):ℂ) • eigenstate (r:ℂ) := by
  unfold eigenstate
  rw [actual_triple_exact]
  funext s
  have hrc : (r:ℂ)^2=3 := by exact_mod_cast hr
  simpa [toState] using pauli_orientation_eigen (r:ℂ) hrc (bOf (s 0)) (bOf (s 1)) (bOf (s 2)) (bOf (s 3))

#print axioms actual_J_action
#print axioms actual_gauss
#print axioms actual_triple_exact
#print axioms eigenstate_grasp
end
end LQG.Geometry.HalfSpinActual
