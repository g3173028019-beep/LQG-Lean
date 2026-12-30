import Std
/-! Actual ordinary multiplicity-free fusion, before the semiclassical
wall: constructive support for every colour word, and two distinct
intermediates of EVERY strict nondegenerate polygon with >=4 legs. -/
namespace LQG.Phenomenology.HorizonNeutralPolygon
def tri (y a z:Nat):Prop:=y≤a+z ∧ a≤y+z ∧ z≤y+a ∧ (y+a+z)%2=0
def runs : List Nat→Nat→Prop
| [],z=>z=0
| a::w,z=>∃y,runs w y ∧ tri y a z
def support (w:List Nat)(z:Nat):Prop:=
    z≤w.sum ∧ z%2=w.sum%2 ∧ ∀a∈w,2*a≤w.sum+z
private theorem letter (a:Nat)(w:List Nat)(h:a∈w):a≤w.sum:=by
  induction w with
  | nil=>simp at h
  | cons b w ih=>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e|e
    · omega
    · have r:=ih e;omega
theorem all_words (w:List Nat)(z:Nat):runs w z ↔ support w z:=by
  induction w generalizing z with
  | nil=>simp [runs,support] <;> omega
  | cons a w ih=>
    constructor
    · rintro ⟨y,hy,ht⟩
      obtain ⟨h1,h2,h3⟩:support w y:=(ih y).mp hy
      obtain ⟨t1,t2,t3,t4⟩:=ht
      unfold support;rw [List.sum_cons]
      refine ⟨by omega,by omega,?_⟩
      intro b h
      rcases List.mem_cons.mp h with e|e
      · omega
      · have v:=h3 b e;omega
    · intro h
      unfold support at h;rw [List.sum_cons] at h
      obtain ⟨h1,h2,h3⟩:=h
      have ha:=h3 a (by simp)
      by_cases m:w.sum≤a+z
      · refine ⟨w.sum,(ih _).mpr ?_,?_⟩
        · refine ⟨by omega,rfl,?_⟩
          intro b hb;have hv:=letter b w hb;omega
        · unfold tri;omega
      · refine ⟨a+z,(ih _).mpr ?_,?_⟩
        · refine ⟨by omega,by omega,?_⟩
          intro b hb;have hv:=h3 b (List.mem_cons_of_mem _ hb);omega
        · unfold tri;omega
theorem strict_two_channels (a b:Nat)(w:List Nat)(ha:0<a)(hb:0<b)
    (two:2≤w.sum)(room:∀j∈w,j+1≤w.sum)
    (par:(a+b+w.sum)%2=0)(sa:2*a+2≤a+b+w.sum)
    (sb:2*b+2≤a+b+w.sum)(sw:∀j∈w,2*j+2≤a+b+w.sum):
    ∃u v,u≠v ∧ tri a b u ∧ tri a b v ∧ runs w u ∧ runs w v:=by
  by_cases m:a+b≤w.sum
  · refine ⟨a+b,a+b-2,by omega,by unfold tri;omega,by unfold tri;omega,
       (all_words _ _).mpr ?_,(all_words _ _).mpr ?_⟩
    · refine ⟨by omega,by omega,?_⟩
      intro j hj;have h:=sw j hj;omega
    · refine ⟨by omega,by omega,?_⟩
      intro j hj;have h:=sw j hj;omega
  · refine ⟨w.sum,w.sum-2,by omega,by unfold tri;omega,by unfold tri;omega,
       (all_words _ _).mpr ?_,(all_words _ _).mpr ?_⟩
    · refine ⟨by omega,rfl,?_⟩
      intro j hj;have h:=room j hj;omega
    · refine ⟨by omega,by omega,?_⟩
      intro j hj;have h:=room j hj;omega
/-- At the maximal output the penultimate channel is uniquely forced
to be maximal too. Recursion leaves exactly one fusion history. -/
theorem maximal_forces (a y:Nat)(w:List Nat)(hy:runs w y)(ht:tri y a (a+w.sum)):
    y=w.sum:=by
  have h:=((all_words _ _).mp hy).1
  unfold tri at ht;omega
end LQG.Phenomenology.HorizonNeutralPolygon
#print axioms LQG.Phenomenology.HorizonNeutralPolygon.all_words
#print axioms LQG.Phenomenology.HorizonNeutralPolygon.strict_two_channels
