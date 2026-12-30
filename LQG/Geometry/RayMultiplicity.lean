import LQG.Geometry.CoherentMatchingTensor
/-! A finite SU(2) coherent packet can contain repeated or proportional
spinors. Encode the finitely many projective rays with arbitrary labels.
A pairing with nonzero determinant on every edge exists exactly when
no one ray occupies more than half the slots. This is stronger than the
bare fusion-rank criterion on representation labels. -/
namespace LQG.Geometry.RayMultiplicity
open LQG.Geometry.CoherentMatchingTensor
def proper : Nat→List Nat→Prop
  | 0,v => v=[]
  | _+1,[] => False
  | n+1,p::t => ∃h∈holesG t, p≠h.1 ∧ proper n h.2

theorem slots {A:Type} (v:List A) : (holesG v).map Prod.fst=v := by
  induction v with
  | nil => rfl
  | cons p t ih => simpa only [holesG,List.map_cons,List.map_map,Function.comp_def] using congrArg (List.cons p) ih

theorem remove_len {A:Type} (v:List A) (h:A×List A) (hm:h∈holesG v) :
    v.length=h.2.length+1 := by
  induction v generalizing h with
  | nil => simp [holesG] at hm
  | cons p t ih =>
    simp only [holesG,List.mem_cons,List.mem_map] at hm
    rcases hm with rfl|⟨x,hx,rfl⟩
    · rfl
    · simpa using congrArg Nat.succ (ih x hx)

theorem remove_count (v:List Nat) (h:Nat×List Nat) (hm:h∈holesG v) (r:Nat) :
    v.count r=(h.1::h.2).count r := by
  induction v generalizing h with
  | nil => simp [holesG] at hm
  | cons p t ih =>
    simp only [holesG,List.mem_cons,List.mem_map] at hm
    rcases hm with rfl|⟨x,hx,rfl⟩
    · rfl
    · have hh:=ih x hx;simp only [List.count_cons] at hh ⊢;omega

theorem count_two (v:List Nat) {p q:Nat} (h:p≠q) : v.count p + v.count q ≤ v.length := by
  induction v with
  | nil => simp
  | cons a t ih =>
    by_cases ha:a=p
    · subst a;simp [h];omega
    · by_cases hq:a=q
      · subst a;simp [ha];omega
      · simp [ha,hq];omega

theorem choose_partner (n p:Nat) (v:List Nat) (hl:(p::v).length=n+1+(n+1))
    (hb:∀r,(p::v).count r≤n+1) :
    ∃q∈v,p≠q ∧ ∀r,r≠p→r≠q→(p::v).count r≤n := by
  by_cases sat:∃q,p≠q ∧ (p::v).count q=n+1
  · obtain ⟨q,hq,hs⟩:=sat
    rw [List.count_cons_of_ne hq] at hs
    have hm:q∈v := List.count_pos_iff.mp (by omega)
    refine ⟨q,hm,hq,?_⟩
    intro r hr hq'
    have ht:=count_two v hq'
    rw [List.count_cons_of_ne (Ne.symm hr)]
    simp only [List.length_cons] at hl
    omega
  · have exists_other:∃q∈v,p≠q := by
      apply Classical.byContradiction
      intro hn
      have hc:(p::v).count p=(p::v).length := List.count_eq_length.mpr (by
        intro b hb
        rcases List.mem_cons.mp hb with he|he
        · exact he.symm
        · exact Classical.byContradiction (fun hh=>hn ⟨b,he,hh⟩))
      have hp:=hb p;omega
    obtain ⟨q,hq,hne⟩:=exists_other
    refine ⟨q,hq,hne,?_⟩
    intro r hr _
    have hr' :=hb r
    have h:(p::v).count r≠n+1 := fun e=>sat ⟨r,Ne.symm hr,e⟩
    omega

/-- No ordering of rays, generic-position, or equal-spins assumption. -/
theorem proper_iff (n:Nat) (v:List Nat) :
    proper n v ↔ v.length=n+n ∧ ∀r,v.count r≤n := by
  induction n generalizing v with
  | zero =>
    change v=[] ↔ _
    constructor
    · rintro rfl;simp
    · intro h; exact List.length_eq_zero_iff.mp h.1
  | succ n ih =>
    cases v with
    | nil => simp [proper]
    | cons p t =>
      constructor
      · rintro ⟨h,hm,hp,hr⟩
        have ht:=remove_len t h hm
        have hh:=(ih _).mp hr
        constructor
        · simp only [List.length_cons];omega
        · intro r
          have hc:=remove_count t h hm r
          have hbound:=hh.2 r
          by_cases er:p=r
          · subst r;simp [List.count_cons_of_ne (Ne.symm hp)] at hc ⊢;omega
          · by_cases eq:h.1=r
            · subst r;simp [er] at hc ⊢;omega
            · simp [er,eq] at hc ⊢;omega
      · rintro ⟨hl,hb⟩
        obtain ⟨q,hq,hneq,hremain⟩:=choose_partner n p t hl hb
        have hm:q∈(holesG t).map Prod.fst := by rw [slots];exact hq
        obtain ⟨h,hh,he⟩:=List.mem_map.mp hm
        change h.1=q at he;subst q
        refine ⟨h,hh,hneq,(ih _).mpr ⟨?_,?_⟩⟩
        · have hlen:=remove_len t h hh;simp only [List.length_cons] at hl;omega
        · intro r
          have hc:=remove_count t h hh r
          have hbound:=hb r
          by_cases er:p=r
          · subst r;simp [List.count_cons_of_ne (Ne.symm hneq)] at hc hbound;omega
          · by_cases eq:h.1=r
            · subst r;simp [er] at hc hbound;omega
            · have hr:=hremain r (Ne.symm er) (Ne.symm eq)
              simp [er,eq] at hc hr;omega

#print axioms proper_iff
end LQG.Geometry.RayMultiplicity
