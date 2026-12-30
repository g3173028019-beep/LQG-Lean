import LQG.SpinFoam.MelonCycleSyndrome

/-! Exact binary residual phase counts for partial cycle resonance
sets. One specified cycle leaves four syndrome values, two distinct
cycles leave two, and a triple leaves two exactly when it is a
line of the seven-point binary cycle space (otherwise one).
At least four distinct cycle tests leave only the zero syndrome.
Each syndrome has eight free central-node gauge patterns. These
finite counts supplement the exponent-two torsion theorem; no
assumption is made here that a real noncentral phase lies on the
binary locus. -/
namespace LQG.SpinFoam.BulkParity

def syndromes : List Syndrome :=
  [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,
   ⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]

def selected (L:List (Fin 7)) (s:Syndrome) : Bool :=
  L.all (fun i=>!(linearTest s i))

def compatibleSyndromes (L:List (Fin 7)) : List Syndrome :=
  syndromes.filter (selected L)

def countSyndromes (L:List (Fin 7)) := (compatibleSyndromes L).length

def rowSyndrome (i:Fin 7) : Syndrome :=
  if i.val=0 then ⟨true,true,true⟩
  else if i.val=1 then ⟨true,false,false⟩
  else if i.val=2 then ⟨false,true,false⟩
  else if i.val=3 then ⟨false,false,true⟩
  else if i.val=4 then ⟨false,true,true⟩
  else if i.val=5 then ⟨true,false,true⟩
  else ⟨true,true,false⟩

def xorSyndrome (a b:Syndrome) : Syndrome :=
  ⟨a.s1 ^^ b.s1,a.s2 ^^ b.s2,a.s3 ^^ b.s3⟩

def line (i j k:Fin 7) : Prop := xorSyndrome (rowSyndrome i) (rowSyndrome j)=rowSyndrome k

instance (i j k:Fin 7) : Decidable (line i j k) := by unfold line;infer_instance

theorem count_no_constraints : countSyndromes []=8 := by decide

theorem count_single (i:Fin 7) : countSyndromes [i]=4 := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem count_pair (i j:Fin 7) (h:i≠j) : countSyndromes [i,j]=2 := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact False.elim (h rfl) | decide

theorem count_triple (i j k:Fin 7) (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    countSyndromes [i,j,k]=if line i j k then 2 else 1 := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact False.elim (hij rfl) | exact False.elim (hik rfl) | exact False.elim (hjk rfl) | decide

theorem selected_iff (L : List (Fin 7)) (s : Syndrome) :
    selected L s=true ↔ ∀i∈L,linearTest s i=false := by
  simp [selected,List.all_eq_true]

theorem compatible_large (L : List (Fin 7)) (hL:L.Nodup) (h4:4≤L.length) :
    compatibleSyndromes L=[noSyndrome] := by
  have H : ∀ s∈syndromes, selected L s = (s == noSyndrome) := by
    intro s hs
    by_cases h : selected L s=true
    · have E:=four_sign_tests_force_zero s L hL h4 ((selected_iff _ _).mp h)
      rw [h,E]
      decide
    · have n : s≠noSyndrome := by
        intro he
        apply h
        rw [he,selected_iff]
        intro i _
        rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h' : selected L s=false := by cases hS : selected L s <;> simp_all
      rw [h']
      simp [n]
  unfold compatibleSyndromes
  have E : syndromes.filter (selected L)=syndromes.filter (fun s=>s==noSyndrome) :=
    List.filter_congr H
  rw [E]
  decide

theorem count_large (L : List (Fin 7)) (hL:L.Nodup) (h4:4≤L.length) :
    countSyndromes L=1 := by rw [countSyndromes,compatible_large L hL h4];rfl

def lines : List (Fin 7×Fin 7×Fin 7) :=
  [(0,1,4),(0,2,5),(0,3,6),(1,2,6),(1,3,5),(2,3,4),(4,5,6)]

theorem seven_lines : lines.length=7 ∧ lines.Nodup := by decide

theorem sorted_lines_exact (i j k:Fin 7) (hi:i.val<j.val) (hj:j.val<k.val) :
    line i j k ↔ (i,j,k)∈lines := by
  rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases seven_cases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | decide | omega

#print axioms count_single
#print axioms count_pair
#print axioms count_triple
#print axioms count_large
#print axioms sorted_lines_exact
end LQG.SpinFoam.BulkParity
