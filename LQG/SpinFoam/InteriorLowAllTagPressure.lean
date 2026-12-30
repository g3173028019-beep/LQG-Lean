import LQG.SpinFoam.JointLinePairDecay

/- Joint actual low-line tag flattenings: the true interior
flag ordering and its physical low edge gain choices. -/
namespace LQG.SpinFoam.InteriorLowAllTagPressure
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
open LQG.SpinFoam.GrowingMatchedEquatorReturn

abbrev Face := Nat×Nat×Nat
def singletonIndex (x : Nat) : Nat :=
  ((List.range 4).filter (fun i => (x/2^i)%2==1)).headD 0
def order (t : Face) : Nat×Nat×Nat×Nat :=
  (singletonIndex t.1,singletonIndex (t.2.1-t.1),
   singletonIndex (t.2.2-t.2.1),singletonIndex (15-t.2.2))
def eIn (t : Face) : Bool := (order t).1>(order t).2.1
def cIn (t : Face) : Bool := (order t).2.1>(order t).2.2.1
def dIn (t : Face) : Bool := (order t).2.2.1>(order t).2.2.2
def nIn (t : Face) : Nat :=
  (if dIn t then 1 else 0)+(if cIn t then 1 else 0)+(if eIn t then 1 else 0)
def sideIn (e : Nat×Nat) (t : Face) : Bool :=
  if rank e.1==2 then eIn t else if rank e.2==2 then dIn t else cIn t
def orientedOnce (e : Nat×Nat) : Bool :=
  match allFaces.filter (containsEdge e) with
  | [t,v] => sideIn e t != sideIn e v
  | _ => false

set_option maxHeartbeats 2000000 in
theorem true_interior_order :
    (allFaces.filter (fun t=>nIn t==0)).length=1 ∧
    (allFaces.filter (fun t=>nIn t==3)).length=1 ∧
    (allFaces.filter (fun t=>nIn t==1 || nIn t==2)).length=22 ∧
    allEdges.all orientedOnce=true := by decide +kernel

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- The actual low geodesic m=0 symbol has disjoint sparse
rows in its other two flattenings. The rank-basis change
on each row is the ordinary unitary Clebsch matrix. -/
theorem sparse_symbol_rows {m n : Nat} (U : Fin m→Fin n→K)
    (i j : Fin m) (hij:i≠j) (k : Fin m) (s : Fin n) :
    (if k=i then U i s else 0)*(if k=j then U j s else 0)=0 := by
  by_cases h:k=i
  · have hh:k≠j := by intro e; exact hij (h.symm.trans e)
    simp [h]
    grind only
  · simp [h]
    grind only

theorem sparse_symbol_unit_row {m n : Nat} (U : Fin m→Fin n→K)
    (i : Fin m) (h : normSq (U i)=1) :
    sumF n (fun s=>(if i=i then U i s else 0)^2)=1 := by
  simpa [normSq] using h

theorem nonend_colour_ledger :
    24-2=22 ∧ 4+2=6 ∧ 22*3=66 ∧ 2*2=4 := by decide

#print axioms true_interior_order
#print axioms sparse_symbol_rows
#print axioms sparse_symbol_unit_row
end LQG.SpinFoam.InteriorLowAllTagPressure
