import LQG.Geometry.AllHalfProjectorCoefficients
/-! Exact all-valence spin-half singlet projector in the standard J_z
magnetic basis. A common bit position in the ordered pair (row word A,
column word B) is represented by (a,b). Expanding the total lowering or
raising operator means summing over every actual slot, not just over
occupation labels postulated for the matrix. The certificates here hold for
arbitrary words of length 2n, not just the cubic example. -/
namespace LQG.Geometry.AllHalfMagneticProjector
open LQG.Geometry.AllHalfProjectorCoefficients
abbrev BitPair := Bool × Bool
abbrev Word := List BitPair

def occ (z:BitPair) (v:Word) : Nat := v.count z
def l (v:Word) := occ (true,true) v
def left (v:Word) := l v + occ (true,false) v
def right (v:Word) := l v + occ (false,true) v
def balanced (n:Nat) (v:Word) : Prop := v.length=n+n ∧ left v=n ∧ right v=n
def raised (n:Nat) (v:Word) : Prop := v.length=n+n ∧ left v=n ∧ right v=n+1
def agrees (v:Word) : Prop := occ (true,false) v=0 ∧ occ (false,true) v=0
instance (v:Word) : Decidable (agrees v) := inferInstanceAs (Decidable (_=0 ∧ _=0))

theorem total (v:Word) :
    l v+occ (true,false) v+occ (false,true) v+occ (false,false) v=v.length := by
  induction v with
  | nil => decide
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [l,occ,List.count_cons] at * <;> omega

/-- All possible locations of an individual spin operation, carrying the
omitted remainder of the word. Occurrences are distinct even for equal bits. -/
def holes : Word→List (BitPair×Word)
  | [] => []
  | p::v => (p,v)::(holes v).map (fun h=>(h.1,p::h.2))

theorem holes_slots (v:Word) : (holes v).map Prod.fst=v := by
  induction v with
  | nil => rfl
  | cons p t ih => simpa only [holes,List.map_cons,List.map_map,Function.comp_def] using congrArg (List.cons p) ih

theorem overlap_hole (v:Word) (h:BitPair×Word) (hh:h∈holes v) :
    l v=l (h.1::h.2) := by
  induction v generalizing h with
  | nil => simp [holes] at hh
  | cons p t ih =>
    simp only [holes,List.mem_cons,List.mem_map] at hh
    rcases hh with rfl|⟨old,hm,rfl⟩
    · rfl
    · have ho:=ih old hm
      unfold l occ at *
      have eq:List.count (true,true) (old.1::p::old.2)=
        List.count (true,true) (p::old.1::old.2) := by simp [List.count_cons];omega
      rw [eq]
      simp only [List.count_cons] at ho ⊢
      omega

def upTerm (n:Nat) (h:BitPair×Word) : Int :=
  if h.1.2 then 0 else coeff n (l ((h.1.1,true)::h.2))
def downTerm (n:Nat) (h:BitPair×Word) : Int :=
  if h.1.2 then coeff n (l ((h.1.1,false)::h.2)) else 0

def addOne (n:Nat) (v:Word) := ((holes v).map (upTerm n)).sum
def removeOne (n:Nat) (v:Word) := ((holes v).map (downTerm n)).sum

def upSlot (n d:Nat) (p:BitPair) : Int :=
  if p.2 then 0 else if p.1 then coeff n (d+1) else coeff n d
def downSlot (n d:Nat) (p:BitPair) : Int :=
  if p.2 then if p.1 then coeff n (d-1) else coeff n d else 0

theorem flatten_up (n:Nat) (v:Word) :
    addOne n v=(v.map (upSlot n (l v))).sum := by
  unfold addOne
  have eq:(holes v).map (fun h=>upSlot n (l v) h.1)=v.map (upSlot n (l v)) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map (upSlot n (l v))) (holes_slots v)
  rw [←eq]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨⟨a,b⟩,t⟩ hp
  have h:=overlap_hole v _ hp
  cases a <;> cases b <;>
    simp [upTerm,upSlot,Function.comp_def,l,occ,List.count_cons] at h ⊢ <;> grind

theorem flatten_down (n:Nat) (v:Word) :
    removeOne n v=(v.map (downSlot n (l v))).sum := by
  unfold removeOne
  have eq:(holes v).map (fun h=>downSlot n (l v) h.1)=v.map (downSlot n (l v)) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map (downSlot n (l v))) (holes_slots v)
  rw [←eq]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨⟨a,b⟩,t⟩ hp
  have h:=overlap_hole v _ hp
  cases a <;> cases b <;>
    simp [downTerm,downSlot,Function.comp_def,l,occ,List.count_cons] at h ⊢ <;> grind

theorem up_count (n d:Nat) (v:Word) :
    (v.map (upSlot n d)).sum=(occ (true,false) v:Int)*coeff n (d+1)+(occ (false,false) v:Int)*coeff n d := by
  induction v with
  | nil => simp [occ]
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [upSlot,occ,List.count_cons] at * <;> grind

theorem down_count (n d:Nat) (v:Word) :
    (v.map (downSlot n d)).sum=(l v:Int)*coeff n (d-1)+(occ (false,true) v:Int)*coeff n d := by
  induction v with
  | nil => simp [l,occ]
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [downSlot,l,occ,List.count_cons] at * <;> grind

/-- Pointwise identity for every pair of n-subsets:
(n+1)! I = K + X R, X(A,T)=K coefficient at |A∩T|,
R(T,B)=1 exactly when a spin in B is lowered into T. -/
theorem kernel_complete (n:Nat) (v:Word) (hb:balanced n v) :
    coeff n (l v)+addOne n v=if agrees v then fac (n+1) else 0 := by
  rcases hb with ⟨hlen,hA,hB⟩
  have ht:=total v
  unfold left at hA;unfold right at hB
  have ha:occ (true,false) v=n-l v := by omega
  have hz:occ (false,false) v=l v := by omega
  have hd:agrees v ↔ l v=n := by unfold agrees;omega
  simp only [hd]
  rw [flatten_up,up_count,ha,hz]
  rw [←Int.add_assoc]
  exact all_completions (by omega)

/-- Pointwise R K=0, on every pair (n+1)-subset and n-subset.
Consequently (n+1)!⁻¹ K is the self-adjoint projection onto the whole
zero-weight total-lowering kernel. Real/complex extension uses only the
displayed integer identities and positivity of (n+1)!. -/
theorem kernel_killed (n:Nat) (v:Word) (hb:raised n v) : removeOne n v=0 := by
  rcases hb with ⟨hlen,hA,hB⟩
  have ht:=total v
  unfold left at hA;unfold right at hB
  have hz:occ (false,true) v=n+1-l v := by omega
  rw [flatten_down,down_count,hz]
  exact all_removals (by omega) (by omega)

#print axioms holes_slots
#print axioms flatten_up
#print axioms kernel_complete
#print axioms kernel_killed
end LQG.Geometry.AllHalfMagneticProjector
