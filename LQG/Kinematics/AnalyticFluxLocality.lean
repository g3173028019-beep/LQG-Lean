import LQG.Kinematics.AnalyticFluxPulse
/-! The insertion at a given parameter is local in the *actual* compact
subarc. This lets every cylinder use exactly its own finite set of
contacts, even if a full analytic carrier crosses the surface infinitely
often. Lemmas are pointwise, not just after quotienting by null sets. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open PL Set
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def Agree (q:Request) (a b:Edge→SU2):Prop:=∀s∈region q,∀t∈region q,a (arc q.1 s t)=b (arc q.1 s t)
theorem agree_refl (q:Request) (a:Edge→SU2):Agree q a a:=fun _ _ _ _=>rfl
theorem agree_trans {q:Request} {a b d:Edge→SU2} (h:Agree q a b) (k:Agree q b d):Agree q a d:=
  fun s hs t ht=>(h s hs t ht).trans (k s hs t ht)
theorem agree_symm {q:Request} {a b:Edge→SU2} (h:Agree q a b):Agree q b a:=fun s hs t ht=>(h s hs t ht).symm
theorem exterior {S:Level} {p:ℝ} {q:Request} (outside:p∉region q) {s t:ℝ} (hs:s∈region q) (ht:t∈region q):
    active S p (q.1,s) ↔ active S p (q.1,t):=by
  change ¬(min q.2.1 q.2.2 ≤ p ∧ p ≤ max q.2.1 q.2.2) at outside
  have side:p < min q.2.1 q.2.2 ∨ max q.2.1 q.2.2 < p:=by by_contra! k;exact outside ⟨k.1,k.2⟩
  rcases side with lo|hi
  · have ps:=lo.trans_le hs.1;have pt:=lo.trans_le ht.1;simp [active,ps,pt,ps.asymm,pt.asymm]
  · have sp:=hs.2.trans_lt hi;have tp:=ht.2.trans_lt hi;simp [active,sp,tp,sp.asymm,tp.asymm]
theorem irrelevant {S:Level} {p:ℝ} {q:Request} (absent:p∉contacts S q) (h:Point→SU2) (a:Edge→SU2):
    Agree q (pulse S p h a) a:=by
  intro s hs t ht;apply same
  by_cases loc:p∈region q
  · by_cases all:contained S q.1
    · simp [active,all]
    · have ne:height S q.1 p≠0:=fun z=>absent ((is_contact all).mpr ⟨loc,z⟩)
      simp [active,ne]
  · exact exterior loc hs ht
theorem congr_pulse {S:Level} {q:Request} {a b:Edge→SU2} (cmp:Agree q a b) (p:ℝ) (h:Point→SU2):
    Agree q (pulse S p h a) (pulse S p h b):=by
  intro s hs t ht
  by_cases loc:p∈region q
  · have as:=cmp s hs p loc;have atEnd:=cmp p loc t ht;unfold arc at as atEnd
    by_cases l:active S p (q.1,s) <;> by_cases r:active S p (q.1,t) <;>
      simp only [arc,pulse,l,r,if_true,if_false,insertAt] <;>
      first | exact cmp s hs t ht | rw [as,atEnd]
  · have eq:=exterior (S:=S) loc hs ht
    rw [same eq,same eq];exact cmp s hs t ht
theorem batch_local {S:Level} (q:Request) (P:List ℝ) (h:Point→SU2) (a:Edge→SU2):
    Agree q (batch S h P a) (batch S h (P.filter fun p=>p∈contacts S q) a):=by
  induction P with
  | nil=>exact agree_refl _ _
  | cons p ps ih=>
    by_cases present:p∈contacts S q
    · simpa [batch,List.filter,present] using congr_pulse (S:=S) ih p h
    · simpa [batch,List.filter,present] using agree_trans (irrelevant present h (batch S h ps a)) ih
theorem sort_cut {small big:Finset ℝ} (inc:small⊆big):
    (big.sort (·≤·)).filter (fun p=>p∈small)=small.sort (·≤·):=by
  let L:=(big.sort (·≤·)).filter (fun p=>p∈small)
  have eq:L.toFinset=small:=by ext x;simp [L,and_iff_right_of_imp (fun (h:x∈small)=>inc h)]
  have ord:L.SortedLT:=(big.sortedLT_sort.pairwise.sublist (List.filter_sublist ..)).sortedLT
  exact (eq ▸ ord.sort_toFinset).symm
theorem finite_reduction {S:Level} (q:Request) (B:Finset ℝ) (inc:contacts S q⊆B) (h:Point→SU2) (a:Edge→SU2):
    batch S h B.sort a (.inr q)=batch S h (contacts S q).sort a (.inr q):=by
  have eq:=batch_local (S:=S) q B.sort h a;rw [sort_cut inc] at eq
  exact eq q.2.1 left_mem_uIcc q.2.2 right_mem_uIcc
#print axioms irrelevant
#print axioms batch_local
#print axioms finite_reduction
end LQG.Kinematics.Graph.Curved.Flux
