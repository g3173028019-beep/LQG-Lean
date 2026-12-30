import Lean
namespace LQG.SpinFoam.HypercubeVirtualMatching
def sep {V : Type} (a b c d : V) : Prop := a≠c ∧ a≠d ∧ b≠c ∧ b≠d
theorem twoPeerEdges {V : Type} (H : V→V→Prop) (a b c d : V)
 (hc : sep a b c d) (hab : a≠b) (hcd : c≠d) (he : H a b)
 (hca : ¬H c a) (hdb : ¬H d b) (h1 : ∃p,H c p) (h2 : ∃q,H d q)
 (loopless : ∀ i, ¬H i i) :
 ∃ i j k l, H i j ∧ H k l ∧ sep i j k l := by
 obtain ⟨p,hp⟩ := h1
 obtain ⟨q,hq⟩ := h2
 unfold sep at hc ⊢
 by_cases hpb : p=b
 · subst p
   by_cases hqa : q=a
   · subst q
     exact ⟨c,b,d,a,hp,hq,by grind only⟩
   · exact ⟨a,b,d,q,he,hq,by grind only⟩
 · exact ⟨a,b,c,p,he,hp,by grind only⟩
theorem dyadicBalance (i j h : Int) (hD : i≤h) (hM : 3*j≤h) :
 6*j-3*h≤-i := by omega
#print axioms twoPeerEdges
end LQG.SpinFoam.HypercubeVirtualMatching
