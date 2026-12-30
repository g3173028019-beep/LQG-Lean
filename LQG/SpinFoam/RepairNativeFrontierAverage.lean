import LQG.SpinFoam.RepairNativeInversionFrontier

/-! The literal average of the actual ordered physical frontier gains
is the existing mixed-side pressure pencil, with no assumed count. -/
namespace LQG.SpinFoam.RepairNativeInversionFrontier
open FiniteJSmallRadialComplement RepairBandPressure RepairMatchingAnchor
open Finset
noncomputable section

def roleGain (t:Flag) (da db:Flag→Fin 3→ℝ) (fa fb:Flag→ℝ) : FrontRole→ℝ
  | .endA=>fa t
  | .endB=>fb t
  | .mixedA i=>da t i
  | .mixedB i=>db t i

private def allRoles : List FrontRole := [.endA,.endB,.mixedA 0,.mixedA 1,.mixedA 2,.mixedB 0,.mixedB 1,.mixedB 2]
private theorem role_mem (r:FrontRole) : r ∈ allRoles := by
  cases r with
  | endA=>simp [allRoles]
  | endB=>simp [allRoles]
  | mixedA i=>fin_cases i <;> simp [allRoles]
  | mixedB i=>fin_cases i <;> simp [allRoles]
private theorem roleBEq (r s:FrontRole) : (r==s)=decide (r=s) := by
  have h : ∀ a∈allRoles,∀ b∈allRoles,(a==b)=decide (a=b) := by decide +kernel
  exact h r (role_mem r) s (role_mem s)

set_option maxHeartbeats 400000 in
private theorem sum_role_gain (rs:List FrontRole) (t:Flag)
    (da db:Flag→Fin 3→ℝ) (fa fb:Flag→ℝ) :
    (rs.map (roleGain t da db fa fb)).sum =
      (countRole rs .endA:ℝ)*fa t+(countRole rs .endB:ℝ)*fb t+
      (countRole rs (.mixedA 0):ℝ)*da t 0+(countRole rs (.mixedB 0):ℝ)*db t 0+
      (countRole rs (.mixedA 1):ℝ)*da t 1+(countRole rs (.mixedB 1):ℝ)*db t 1+
      (countRole rs (.mixedA 2):ℝ)*da t 2+(countRole rs (.mixedB 2):ℝ)*db t 2 := by
  induction rs with
  | nil=>simp [countRole]
  | cons r rs ih=>
    simp only [List.map_cons,List.sum_cons,ih]
    cases r with
    | endA=>simp [countRole,roleGain,List.filter_cons,roleBEq]; ring
    | endB=>simp [countRole,roleGain,List.filter_cons,roleBEq]; ring
    | mixedA i=>fin_cases i <;> simp [countRole,roleGain,List.filter_cons,roleBEq] <;> ring
    | mixedB i=>fin_cases i <;> simp [countRole,roleGain,List.filter_cons,roleBEq] <;> ring

/-- The average over all actual translated orders on the native
physical flags equals Eq.(4) of the original mixed-side proof. -/
theorem actual_local_frontier_average (t:Flag)(ht:t∈flags)
    (r:ℕ→ℝ)(m n:PhysicalEdge→ℝ)(h:Flag→ℝ)
    (da db:Flag→Fin 3→ℝ)(fa fb:Flag→ℝ) :
    ((flags.map (fun ref=>roleGain t da db fa fb (actualRole ref t))).sum)/24 =
      RepairMixedSidePressure.gain (coordinates r m n h da db fa fb t) := by
  let rs:=flags.map (fun ref=>actualRole ref t)
  have hc:=actual_counts_by_flag t ht
  unfold exactCounts at hc
  obtain ⟨hfa,hfb,hda0,hdb0,hda1,hdb1,hda2,hdb2⟩:=hc
  rw [show (flags.map (fun ref=>roleGain t da db fa fb (actualRole ref t)))=
    rs.map (roleGain t da db fa fb) from by simp [rs,List.map_map,Function.comp_def]]
  rw [sum_role_gain]
  change countRole rs .endA=1 at hfa
  change countRole rs .endB=1 at hfb
  change countRole rs (.mixedA 0)=3 at hda0
  change countRole rs (.mixedB 0)=3 at hdb0
  change countRole rs (.mixedA 1)=5 at hda1
  change countRole rs (.mixedB 1)=5 at hdb1
  change countRole rs (.mixedA 2)=3 at hda2
  change countRole rs (.mixedB 2)=3 at hdb2
  rw [hfa,hfb,hda0,hdb0,hda1,hdb1,hda2,hdb2]
  simp [RepairMixedSidePressure.gain,coordinates]
  ring

#print axioms actual_local_frontier_average
end
end LQG.SpinFoam.RepairNativeInversionFrontier
