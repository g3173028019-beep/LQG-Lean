import LQG.Continuum.EPRLNativeCP1WedgeRetraction

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open Complex Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 400000

lemma cp1_ratio_deriv (u:ℂ)(ω:Spinor):
    HasDerivAt (fun s:ℝ=>(u+(s:ℂ)*ω.2)/(1+(s:ℂ)*ω.1)) (ω.2-u*ω.1) 0 := by
  have hI:HasDerivAt (fun s:ℂ=>s) 1 0 :=hasDerivAt_id (0:ℂ)
  have hn:HasDerivAt (fun s:ℂ=>u+s*ω.2) ω.2 0 :=by simpa using (hI.mul_const ω.2).const_add u
  have hd:HasDerivAt (fun s:ℂ=>1+s*ω.1) ω.1 0 :=by simpa using (hI.mul_const ω.1).const_add 1
  have hC:HasDerivAt (fun s:ℂ=>(u+s*ω.2)/(1+s*ω.1)) (ω.2-u*ω.1) 0 :=by
    have hden : (fun s:ℂ=>1+s*ω.1) 0≠0 := by simp
    simpa using hn.fun_div hd hden
  exact hC.comp_ofReal (z:=0)

lemma cp1_full_action_eq (S:CriticalConfiguration) (B:NativeBoundaryChart S) (f:Flag)
    (gamma:ℝ) (e:Face) (q:FullLocalDomain) (z:ℂ):
    physicalLocalAction S B f gamma (q+cp1Probe e z)=
      physicalLocalWedge S B f gamma e (q+cp1Probe e z)+
        ∑ i∈univ.erase e,physicalLocalWedge S B f gamma i q := by
  let A : Face→ℂ := fun i=>physicalLocalWedge S B f gamma i (q+cp1Probe e z)
  let C : Face→ℂ := fun i=>physicalLocalWedge S B f gamma i q
  change (∑ i:Face,A i)=A e+∑ i∈univ.erase e,C i
  have hS : (∑ i∈univ.erase e,A i)=∑ i∈univ.erase e,C i :=
    Finset.sum_congr rfl (fun i hi=>cp1_other_wedge S B f gamma e i (Finset.ne_of_mem_erase hi) q z)
  calc
    (∑ i:Face,A i)=(∑ i∈univ.erase e,A i)+A e :=
      (Finset.sum_erase_add (univ:Finset Face) A (mem_univ e)).symm
    _=A e+∑ i∈univ.erase e,C i := (add_comm _ _).trans (congrArg (fun a:ℂ=>A e+a) hS)

#print axioms cp1_ratio_deriv
#print axioms cp1_full_action_eq
end
end LQG.Continuum.EPRLNativeFullChart
