import LQG.SpinFoam.MelonCycleWindings

/-! Character count of the binary square-root monodromy subgroup for
each subset of specified cycle phases. Annihilators are precisely
those binary characters constant on all free-cycle contribution
vectors; hence the result is independent of which free cycle is
omitted. The verified finite formula is
  #annihilators = 2^(min(k,6)) * #zero_syndromes / 8
with k specified distinct cycles. Thus the candidate torus covering
component counts are 1 for k≤2, 1 or 2 according to the seven Fano
lines for k=3, 2 for k=4, 4 for k=5 and 8 for k≥6. Topological
identification of this count with connected components of any
physical phase torus requires continuous lifting; the discrete
monodromy character computation is independent of the dynamical
Lorentzian realization. -/
namespace LQG.SpinFoam.BulkParity

def dotBits (a b : Syndrome) : Bool :=
  ((a.s1 && b.s1) ^^ (a.s2 && b.s2)) ^^ (a.s3 && b.s3)

theorem dot_xor (s a b : Syndrome) :
    dotBits s (xorSyndrome a b)=(dotBits s a ^^ dotBits s b) := by
  obtain ⟨s0,s1,s2⟩:=s
  obtain ⟨a0,a1,a2⟩:=a
  obtain ⟨b0,b1,b2⟩:=b
  cases s0 <;> cases s1 <;> cases s2 <;> cases a0 <;> cases a1 <;> cases a2 <;>
    cases b0 <;> cases b1 <;> cases b2 <;> rfl

def constantCharacter (free : List (Fin 7)) (omitted : Fin 7) (s : Syndrome) : Bool :=
  free.all (fun i=>dotBits s (signContribution i)==dotBits s (signContribution omitted))

def annihilator (free : List (Fin 7)) (omitted : Fin 7) (s : Syndrome) : Bool :=
  free.all (fun i=>!(dotBits s (rootMonodromy (elementaryWinding i omitted))))

theorem constant_iff_annihilator (free : List (Fin 7)) (omitted : Fin 7) (s : Syndrome) :
    constantCharacter free omitted s=annihilator free omitted s := by
  unfold constantCharacter annihilator
  congr 1
  funext i
  rw [elementary_root_flip,dot_xor]
  cases dotBits s (signContribution i) <;> cases dotBits s (signContribution omitted) <;> rfl

theorem omitted_character_independent (free : List (Fin 7)) {o p : Fin 7}
    (ho:o∈free) (hp:p∈free) (s : Syndrome) :
    constantCharacter free o s=true ↔ constantCharacter free p s=true := by
  simp only [constantCharacter,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h i hi
    exact (h i hi).trans (h p hp).symm
  · intro h i hi
    exact (h i hi).trans (h o ho).symm

structure ConstraintMask where
  c0 : Bool
  c1 : Bool
  c2 : Bool
  c3 : Bool
  c4 : Bool
  c5 : Bool
  c6 : Bool
  deriving DecidableEq, Repr

def fixed (m : ConstraintMask) (i : Fin 7) : Bool :=
  if i.val=0 then m.c0 else if i.val=1 then m.c1 else if i.val=2 then m.c2
  else if i.val=3 then m.c3 else if i.val=4 then m.c4 else if i.val=5 then m.c5 else m.c6

def fixedList (m : ConstraintMask) : List (Fin 7) := cycleIndices.filter (fixed m)
def freeList (m : ConstraintMask) : List (Fin 7) := cycleIndices.filter (fun i=>!(fixed m i))

def candidateComponents (m : ConstraintMask) : Nat :=
  let L := freeList m
  (syndromes.filter (constantCharacter L (L.headD 0))).length

theorem exact_component_character_count (m : ConstraintMask) :
    candidateComponents m=
      2^(min (fixedList m).length 6)*countSyndromes (fixedList m)/8 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem one_component_through_two (m : ConstraintMask) (h : (fixedList m).length≤2) :
    candidateComponents m=1 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    first | decide | exfalso; revert h; decide

theorem components_at_four (m : ConstraintMask) (h : (fixedList m).length=4) :
    candidateComponents m=2 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    first | decide | exfalso; revert h; decide

theorem components_at_five (m : ConstraintMask) (h : (fixedList m).length=5) :
    candidateComponents m=4 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    first | decide | exfalso; revert h; decide

theorem components_after_five (m : ConstraintMask) (h : 6≤(fixedList m).length) :
    candidateComponents m=8 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    first | decide | exfalso; revert h; decide

#print axioms constant_iff_annihilator
#print axioms omitted_character_independent
#print axioms exact_component_character_count
end LQG.SpinFoam.BulkParity
