import LQG.Kinematics.PrivateArcHaarRotation
/-! A genuinely private interior point of one geometrical subarc gives
conditional Haar holonomy, independently of an entire (even uncountable)
family of observed words whose actual spatial traces avoid the point.
No disjointness of all edges or of the auxiliary coordinate flags. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut
open PL Set Filter MeasureTheory MeasureTheory.Measure GermDiff
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
def atCut (d:Track) (q:ℝ):Mask where
  side c t:=decide (c=d ∧ (if 0≤q then q<t else t<q))
  base c:=by
    by_cases sign:0≤q
    · simp [sign,not_lt.mpr sign]
    · simp [sign,not_lt.mpr (le_of_not_ge sign)]
def trace (w:List Piece):Set Point:={p|∃e∈w,∃t∈uIcc e.s e.t,point e.c t=p}
theorem changed {e:Piece} {d:Track} {q:ℝ}
    (h:(atCut d q).side e.c e.s ≠ (atCut d q).side e.c e.t):e.c=d ∧ q∈uIcc e.s e.t:=by
  by_cases carrier:e.c=d
  · refine ⟨carrier,?_⟩
    rcases lt_or_ge q (min e.s e.t) with low|lo
    · have a:=low.trans_le (min_le_left e.s e.t);have b:=low.trans_le (min_le_right e.s e.t)
      by_cases sign:0≤q <;> simp [atCut,carrier,sign,a,b,not_lt.mpr a.le,not_lt.mpr b.le] at h
    · rcases le_or_gt q (max e.s e.t) with hi|upper
      · exact ⟨lo,hi⟩
      · have a:=(le_max_left e.s e.t).trans_lt upper;have b:=(le_max_right e.s e.t).trans_lt upper
        by_cases sign:0≤q <;> simp [atCut,carrier,sign,a,b,not_lt.mpr a.le,not_lt.mpr b.le] at h
  · simp [atCut,carrier] at h
theorem avoids {d:Track} {q:ℝ} {w:List Piece} (out:point d q∉trace w):Silent (atCut d q) w:=by
  intro e he;by_contra ne;obtain ⟨k,t⟩:=changed ne;exact out ⟨e,he,q,t,congrArg (fun c=>point c q) k⟩
theorem inner_cross {e:Piece} {q:ℝ} (inside:e.s<q ∧ q<e.t ∨ e.t<q ∧ q<e.s):
    (atCut e.c q).side e.c e.s ≠ (atCut e.c q).side e.c e.t:=by
  rcases inside with ⟨a,b⟩|⟨a,b⟩ <;> by_cases sign:0≤q <;> simp [atCut,sign,a,b,not_lt.mpr a.le,not_lt.mpr b.le]
theorem word_append (a b:List Piece) (z:Pin.Seed):word (a++b) z=word a z*word b z:=by simp [word]
theorem Haar_crossing (M:Mask) {a b:List Piece} (l:Silent M a) (r:Silent M b) (e:Piece)
    (cross:M.side e.c e.s ≠ M.side e.c e.t) (z:Pin.Seed):
    MeasurePreserving (fun h=>word (a++e::b) (shift M h z)) H H:=by
  let L:=word a z*(Pin.atParam z e.c e.s)⁻¹;let R:=Pin.atParam z e.c e.t*word b z
  have lr:MeasurePreserving (fun h:SU2=>L*h*R) H H:=(measurePreserving_mul_right H R).comp (measurePreserving_mul_left H L)
  cases p:M.side e.c e.s <;> cases q:M.side e.c e.t
  · exact (cross (p.trans q.symm)).elim
  · convert lr using 1;funext h;rw [word_append,show word (e::b) _=hol e _*word b _ from rfl,kept _ _ l,kept _ _ r]
    simp [L,R,hol,rel,at_shift,p,q,mul_assoc]
  · convert lr.comp (measurePreserving_inv H) using 1;funext h;rw [word_append,show word (e::b) _=hol e _*word b _ from rfl,kept _ _ l,kept _ _ r]
    simp [L,R,hol,rel,at_shift,p,q,Function.comp_apply,mul_assoc]
  · exact (cross (p.trans q.symm)).elim
theorem private_joint {ι:Type*} (obs:ι→List Piece) (a b:List Piece) (e:Piece) (q:ℝ)
    (inside:e.s<q ∧ q<e.t ∨ e.t<q ∧ q<e.s)
    (left:point e.c q∉trace a) (right:point e.c q∉trace b) (away:∀i,point e.c q∉trace (obs i)):
    MeasurePreserving (fun z:Pin.Seed=>((fun i=>word (obs i) z),word (a++e::b) z)) Pin.NZLaw
      ((Pin.NZLaw.map (fun z i=>word (obs i) z)).prod H):=by
  apply private_field (atCut e.c q) _ _ (measurable_pi_iff.mpr (fun i=>word_meas (obs i))) (word_meas _)
  · intro z h;funext i;exact kept _ _ (avoids (away i)) z h
  · exact Haar_crossing _ (avoids left) (avoids right) e (inner_cross inside)
#print axioms avoids
#print axioms Haar_crossing
#print axioms private_joint
end LQG.Kinematics.Graph.Curved.Atlas.Cut
