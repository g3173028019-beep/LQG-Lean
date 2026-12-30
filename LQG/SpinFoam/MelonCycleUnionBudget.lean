import LQG.SpinFoam.MelonPoleDegreeBudget
import LQG.SpinFoam.MelonCycleResidueCounts

/-! Exact incidence unions at intersections of projected cycle poles.
One triangle visits three faces and one square four. Two distinct
cycles use five faces except two squares, which use all six.
Three distinct cycles use five faces only in a Fano-line triple
consisting of two triangles and their square (the all-square line
uses six); four distinct cycles always use all six. These numbers
control the common polynomial degree budget and the relevant
number of physical ray-alignment conditions at singular strata. -/
namespace LQG.SpinFoam.BulkParity

def simpleCycle (i : Fin 7) : Labels :=
  if i=0 then triangle0 else if i=1 then triangle1 else if i=2 then triangle2
  else if i=3 then triangle3 else if i=4 then square0 else if i=5 then square1 else square2

def visits (i : Fin 7) (e : Fin 6) : Bool := coordinate (simpleCycle i) e==1

def unionVisit (L : List (Fin 7)) (e : Fin 6) : Bool := L.any (fun i=>visits i e)

def unionSize (L : List (Fin 7)) : Nat := sumSix (fun e=>trueBit (unionVisit L e))

theorem union_single (i : Fin 7) :
    unionSize [i]=if i.val<4 then 3 else 4 := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem union_pair (i j : Fin 7) (h:i≠j) :
    unionSize [i,j]=if 4≤i.val ∧ 4≤j.val then 6 else 5 := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact False.elim (h rfl) | decide

theorem union_triple (i j k : Fin 7) (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    unionSize [i,j,k]=
      if line i j k ∧ (i.val<4 ∨ j.val<4 ∨ k.val<4) then 5 else 6 := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact False.elim (hij rfl) | exact False.elim (hik rfl) | exact False.elim (hjk rfl) | decide

def avoiding (e : Fin 6) : List (Fin 7) :=
  cycleIndices.filter (fun i=>!(visits i e))

private theorem six_cases' (i : Fin 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  have E : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 := by omega
  rcases E with h|h|h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))

theorem avoiding_count (e : Fin 6) : (avoiding e).length=3 := by
  rcases six_cases' e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem member_avoiding (e : Fin 6) (i : Fin 7) :
    i∈avoiding e ↔ visits i e=false := by
  simp [avoiding,cycle_indices_all]

theorem four_visits_all (L : List (Fin 7)) (hn : L.Nodup) (h4 : 4≤L.length) (e : Fin 6) :
    unionVisit L e=true := by
  by_cases h : unionVisit L e=true
  · exact h
  · have h0 : unionVisit L e=false := by cases H:unionVisit L e <;> simp_all
    have H : ∀i∈L,visits i e=false := by
      unfold unionVisit at h0
      intro i hi
      have N := List.any_eq_false.mp h0 i hi
      cases H : visits i e <;> simp_all
    have sub : L ⊆ avoiding e := fun {i} hi=>(member_avoiding e i).mpr (H i hi)
    have T := List.Nodup.length_le_of_subset hn sub
    rw [avoiding_count] at T
    omega

theorem union_large (L : List (Fin 7)) (hn : L.Nodup) (h4 : 4≤L.length) :
    unionSize L=6 := by
  have H(e:Fin 6) : unionVisit L e=true := four_visits_all L hn h4 e
  simp [unionSize,sumSix,trueBit,H]

#print axioms union_single
#print axioms union_pair
#print axioms union_triple
#print axioms union_large
end LQG.SpinFoam.BulkParity
