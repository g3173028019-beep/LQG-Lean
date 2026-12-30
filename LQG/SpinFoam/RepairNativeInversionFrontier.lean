import LQG.SpinFoam.RepairBandPressure

/-! The original 24 translated inversion frontiers on the true
Boolean-subset link flags. The rank selected on the smaller side is
computed from the actual neighboring flags, not the coefficients of
an already-assumed local gain. -/
namespace LQG.SpinFoam.RepairNativeInversionFrontier
open FiniteJSmallRadialComplement RepairBandPressure
open RepairMatchingAnchor
open Finset
noncomputable section

/-- The four successive singleton increments of an actual flag. -/
def order (t:Flag) : List Nat := [t.1,t.2.1-t.1,t.2.2-t.2.1,15-t.2.2]

def relativeOrder (ref t:Flag) : List Nat := (order t).map (fun x=>(order ref).idxOf x)

def inversionNumber (ref t:Flag) : Nat :=
  let p:=relativeOrder ref t
  ((List.range 4).map (fun i=>((List.range 4).filter (fun j=>i < j && p[j]! < p[i]!)).length)).sum

def physicalSide (t:Flag) (i:Fin 3) : PhysicalEdge :=
  if i=0 then side0 t else if i=1 then side1 t else side2 t

def neighbor (t:Flag) (i:Fin 3) : Flag :=
  (flags.find? (fun u=>u != t && carries (physicalSide t i) u)).getD t

def incoming (ref t:Flag) (i:Fin 3) : Bool :=
  inversionNumber ref (neighbor t i) < inversionNumber ref t

def descent (ref t:Flag) (i:Fin 3) : Bool :=
  let p:=relativeOrder ref t
  p[i.val+1]! < p[i.val]!

def ranks : List (Fin 3) := [0,1,2]

def swapInc (p:List Nat) (i:Fin 3) : List Nat :=
  (p.set i.val p[i.val+1]!).set (i.val+1) p[i.val]!

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem actual_flag_permutations :
    flags.length=24 ∧ flags.Nodup ∧ (flags.map order).Nodup ∧
    (∀ t∈flags,(order t).Perm [1,2,4,8]) := by decide +kernel

/- Each physical side is incident with exactly one other flag and
crossing it exchanges the corresponding adjacent increments. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem actual_neighbor_swap : ∀ t∈flags,∀ i:Fin 3,
    neighbor t i∈flags ∧ neighbor t i≠t ∧ carries (physicalSide t i) t=true ∧
    carries (physicalSide t i) (neighbor t i)=true ∧
    ((flags.filter (fun u=>u != t && carries (physicalSide t i) u))).length=1 ∧
    order (neighbor t i)=swapInc (order t) i := by decide +kernel

/- All 36 physical side edges are oriented acyclically by the
translated order: crossing the genuine neighboring side raises or
lowers the actual inversion number by exactly one. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem actual_neighbor_inversion : ∀ ref∈flags,∀ t∈flags,∀ i:Fin 3,
    incoming ref t i=descent ref t i ∧
    (if incoming ref t i then inversionNumber ref (neighbor t i)+1=inversionNumber ref t
      else inversionNumber ref t+1=inversionNumber ref (neighbor t i)) := by decide +kernel

/-- The incoming cap A is on the smaller side exactly at zero or
one descent. The outgoing cap B is on the smaller side at two or
three descents. The corresponding side (if any) is the selected
rank of the actual adjacent inversion edge. -/
inductive FrontRole where
  | endA | endB | mixedA (i:Fin 3) | mixedB (i:Fin 3)
  deriving DecidableEq, BEq, Repr

def chooseRole (f:Fin 3→Bool) : FrontRole :=
  match ranks.filter f with
  | []=>.endA
  | [i]=>.mixedA i
  | [_,_]=>.mixedB ((ranks.find? (fun i=>!f i)).getD 0)
  | _=>.endB

def actualRole (ref t:Flag) : FrontRole := chooseRole (incoming ref t)
def permRole (ref t:Flag) : FrontRole := chooseRole (descent ref t)

def countRole (rs:List FrontRole) (r:FrontRole) : Nat := (rs.filter (·==r)).length

def exactCounts (rs:List FrontRole) : Prop :=
  countRole rs .endA=1 ∧ countRole rs .endB=1 ∧
  countRole rs (.mixedA 0)=3 ∧ countRole rs (.mixedB 0)=3 ∧
  countRole rs (.mixedA 1)=5 ∧ countRole rs (.mixedB 1)=5 ∧
  countRole rs (.mixedA 2)=3 ∧ countRole rs (.mixedB 2)=3

instance (rs:List FrontRole) : Decidable (exactCounts rs) := by unfold exactCounts; infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
private theorem permutation_counts_by_flag : ∀ t∈flags,
    exactCounts (flags.map (fun ref=>permRole ref t)) := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
private theorem permutation_counts_by_reference : ∀ ref∈flags,
    exactCounts (flags.map (fun t=>permRole ref t)) := by decide +kernel

theorem actual_role_eq (ref t:Flag) (hr:ref∈flags) (ht:t∈flags) :
    actualRole ref t=permRole ref t := by
  unfold actualRole permRole
  congr 1
  funext i
  exact (actual_neighbor_inversion ref hr t ht i).1

/-- Genuine parity balance and (6,10,6) total selected ranks at every
flag as all 24 translated orders are used. -/
theorem actual_counts_by_flag (t:Flag) (ht:t∈flags) :
    exactCounts (flags.map (fun ref=>actualRole ref t)) := by
  rw [show flags.map (fun ref=>actualRole ref t)=flags.map (fun ref=>permRole ref t) from
    List.map_congr_left fun ref hr=>actual_role_eq ref t hr ht]
  exact permutation_counts_by_flag t ht

theorem actual_counts_by_reference (ref:Flag) (hr:ref∈flags) :
    exactCounts (flags.map (fun t=>actualRole ref t)) := by
  rw [show flags.map (fun t=>actualRole ref t)=flags.map (fun t=>permRole ref t) from
    List.map_congr_left fun t ht=>actual_role_eq ref t hr ht]
  exact permutation_counts_by_reference ref hr

#print axioms actual_neighbor_swap
#print axioms actual_neighbor_inversion
#print axioms actual_counts_by_flag
#print axioms actual_counts_by_reference
end
end LQG.SpinFoam.RepairNativeInversionFrontier
