import LQG.Kinematics.CurvedFluxAdapted
/-! A compact analytic arc has a concrete ordered, surface-adapted mesh.
Even if the two endpoints are on the same side it may have many interior
punctures. Equality of functorial path assignments on this finite list
of adjacent arcs implies equality on the entire requested arc. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open PL Finset Set
attribute [local instance] Classical.decEq Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def points (S:Level) (q:Request):Finset ℝ:={q.2.1,q.2.2}∪contacts S q
theorem outer (S:Level) (q:Request):q.2.1∈points S q ∧ q.2.2∈points S q:=by simp [points]
theorem points_in {S:Level} {q:Request} {x:ℝ} (h:x∈points S q):x∈region q:=by
  rcases mem_union.mp h with endpoints|root
  · rcases mem_insert.mp endpoints with eq|eq
    · rw [eq];exact left_mem_uIcc
    · rw [mem_singleton.mp eq];exact right_mem_uIcc
  · by_cases tangent:contained S q.1
    · simp [contacts,tangent] at root
    · exact ((is_contact tangent).mp root).1
def nCells (S:Level) (q:Request):ℕ:=(points S q).card-1
theorem count (S:Level) (q:Request):(points S q).card=nCells S q+1:=by
  have h:=card_pos.mpr (⟨q.2.1,(outer S q).1⟩:(points S q).Nonempty)
  unfold nCells;omega
def order (S:Level) (q:Request):Fin (nCells S q+1) ≃o points S q:=(points S q).orderIsoOfFin (count S q)
def site (S:Level) (q:Request) (i:Fin (nCells S q+1)):ℝ:=(order S q i).val
theorem monotone_site (S:Level) (q:Request):StrictMono (site S q):=fun _ _ h=>(order S q).strictMono h
theorem contained_cut {S:Level} {q:Request} {l r:ℝ} (hl:l∈region q) (hr:r∈region q):
    contacts S (q.1,l,r)⊆contacts S q:=by
  intro x hx
  by_cases t:contained S q.1
  · simp [contacts,t] at hx
  have hz:=(is_contact (q:=(q.1,l,r)) t).mp hx
  exact (is_contact t).mpr ⟨uIcc_subset_uIcc hl hr hz.1,hz.2⟩
theorem adapted_cell (S:Level) (q:Request) (i:Fin (nCells S q)):
    ∀x∈Ioo (site S q i.castSucc) (site S q i.succ),
      x∉contacts S (q.1,site S q i.castSucc,site S q i.succ):=by
  intro x hx touch
  have inQ:=contained_cut (points_in (order S q i.castSucc).property) (points_in (order S q i.succ).property) touch
  let k:=(order S q).symm ⟨x,mem_union_right _ inQ⟩
  have hk:site S q k=x:=congrArg Subtype.val ((order S q).apply_symm_apply _)
  rw [←hk] at hx
  have l:i.castSucc < k:=(monotone_site S q).lt_iff_lt.mp hx.1
  have r:k < i.succ:=(monotone_site S q).lt_iff_lt.mp hx.2
  change i.val < k.val at l;change k.val < i.val+1 at r;omega
def Comp (f:ℝ→ℝ→SU2):Prop:=∀r s t,f r s*f s t=f r t
theorem ratio {f:ℝ→ℝ→SU2} (comp:Comp f) (u s t:ℝ):f s t=(f u s)⁻¹*f u t:=by rw [←comp u s t,inv_mul_cancel_left]
theorem mesh_word {f:ℝ→ℝ→SU2} (comp:Comp f) {n:ℕ} (x:Fin (n+1)→ℝ) (i j:Fin (n+1)):
    f (x i) (x j)=PL.word n i j (fun k=>f (x k.castSucc) (x k.succ)):=by
  let b (k:Fin (n+1)):=f (x 0) (x k)
  have adj:(fun k:Fin n=>f (x k.castSucc) (x k.succ))=Interval.adjacent n b:=by
    funext k;exact ratio comp (x 0) _ _
  rw [adj,PL.word_on_frames];exact ratio comp _ _ _
theorem compare_paths {f g:ℝ→ℝ→SU2} (hf:Comp f) (hg:Comp g) (S:Level) (q:Request)
    (atoms:∀i:Fin (nCells S q),f (site S q i.castSucc) (site S q i.succ)=g (site S q i.castSucc) (site S q i.succ)):
    f q.2.1 q.2.2=g q.2.1 q.2.2:=by
  let i:=(order S q).symm ⟨q.2.1,(outer S q).1⟩;let j:=(order S q).symm ⟨q.2.2,(outer S q).2⟩
  have a:site S q i=q.2.1:=congrArg Subtype.val ((order S q).apply_symm_apply _)
  have b:site S q j=q.2.2:=congrArg Subtype.val ((order S q).apply_symm_apply _)
  rw [←a,←b,mesh_word hf (site S q) i j,mesh_word hg (site S q) i j,funext atoms]
#print axioms adapted_cell
#print axioms compare_paths
end LQG.Kinematics.Graph.Curved.Flux
