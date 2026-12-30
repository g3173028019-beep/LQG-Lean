import LQG.Kinematics.WilsonFrameRank
/-! Equality on the three shortest positive Wilson levels is **exactly**
one simultaneous Gauss transformation, not merely equality on all
Wilson observables, for arbitrary Euclidean unit-quaternion petal banks.
One rotor works at every label. No finite rank bound or genericity
assumption is imposed on the bank; central and abelian strata are
handled in separate branches. -/
namespace LQG.Kinematics.PetalOrientation
universe u v
variable {R:Type u} [Lean.Grind.CommRing R] [Euclidean R] {E:Type v}
theorem align_bank (A B:E→V R) (gram:∀i j,(A i).dot (A j)=(B i).dot (B j))
    (ori:∀i j k,V.vol (A i) (A j) (A k)=V.vol (B i) (B j) (B k)):
    ∃g:Q R,g.norm=1 ∧ ∀i,g.act (A i)=B i:=by
  by_cases independent:∃i j,(B i).cross (B j)≠V.zero
  · obtain ⟨i,j,ij⟩:=independent
    obtain ⟨g,h,gi,gj⟩:=align_two (A i) (A j) (B i) (B j) (gram i i) (gram j j) (gram i j)
    refine ⟨g,h,?_⟩
    intro l;apply V.rank_three ij
    · simpa only [gi] using (Q.act_dot g h (A l) (A i)).trans (gram l i)
    · simpa only [gj] using (Q.act_dot g h (A l) (A j)).trans (gram l j)
    · simpa only [gi,gj] using (Q.act_vol g h (A l) (A i) (A j)).trans (ori l i j)
  · by_cases nonzero:∃i,B i≠V.zero
    · obtain ⟨i,non⟩:=nonzero
      obtain ⟨g,h,_,gp⟩:=align_fixing V.zero (A i) (B i) (gram i i)
        (by rw [V.dot_comm (A i),V.dot_comm (B i),V.dot_zero,V.dot_zero])
      refine ⟨g,h,?_⟩
      intro l
      have col:(B i).cross (B l)=V.zero:=Classical.byContradiction (fun bad=>independent ⟨i,l,bad⟩)
      apply Eq.symm
      apply V.rank_one non _ _ col
      · simpa only [gp] using ((Q.act_dot g h (A l) (A i)).trans (gram l i)).symm
      · exact ((Q.act_dot g h (A l) (A l)).trans (gram l l)).symm
    · refine ⟨Q.eye,Q.norm_eye,?_⟩
      intro i
      have b:B i=V.zero:=Classical.byContradiction (fun bad=>nonzero ⟨i,bad⟩)
      have a: A i=V.zero:=V.norm_null _ (by rw [gram,b,V.dot_zero])
      rw [Q.identity_act,a,b]

def Simultaneous (A B:E→Q R):Prop:=∃g:Q R,g.norm=1 ∧ ∀i,B i=g.move (A i)
theorem small_implies_gauge (double_inj:∀a b:R,2*a=2*b→a=b) (A B:E→Q R) (small:Small A B):
    Simultaneous A B:=by
  have frame:=recover_frame double_inj A B small
  have s (i:E):(A i).s=(B i).s:=congrArg (fun q=>q.scalar i) frame
  have g (i j:E):(A i).v.dot (A j).v=(B i).v.dot (B j).v:=congrArg (fun q=>q.gram i j) frame
  have d (i j k:E):V.vol (A i).v (A j).v (A k).v=V.vol (B i).v (B j).v (B k).v:=
    congrArg (fun q=>q.oriented i j k) frame
  obtain ⟨k,h,move⟩:=align_bank (fun i=>(A i).v) (fun i=>(B i).v) g d
  refine ⟨k,h,?_⟩
  intro i
  have eq:(k.move (A i)).v=(B i).v:=(Q.move_vector ..).trans (move i)
  apply Q.ext
  · rw [Q.move_scalar _ _ h,s]
  · exact congrArg V.x eq.symm
  · exact congrArg V.y eq.symm
  · exact congrArg V.z eq.symm
theorem gauge_implies_small {A B:E→Q R} (h:Simultaneous A B):Small A B:=by
  obtain ⟨g,hg,act⟩:=h
  constructor
  · intro i;rw [act];exact (Q.tr_conjugate _ _ hg).symm
  · intro i j;rw [act,act,Q.move_product _ _ _ hg];exact (Q.tr_conjugate _ _ hg).symm
  · intro i j k;rw [act,act,act,Q.move_product _ _ _ hg,Q.move_product _ _ _ hg]
    exact (Q.tr_conjugate _ _ hg).symm

theorem orbit_iff_short (double_inj:∀a b:R,2*a=2*b→a=b) (A B:E→Q R):
    Simultaneous A B ↔ Small A B:=⟨gauge_implies_small,small_implies_gauge double_inj A B⟩
theorem orbit_iff_all (double_inj:∀a b:R,2*a=2*b→a=b) (A B:E→Q R):
    Simultaneous A B ↔ ∀w:List (E×Bool),(hol A w).tr=(hol B w).tr :=
  (orbit_iff_short double_inj A B).trans (all_signed_iff double_inj A B).symm
#print axioms align_bank
#print axioms orbit_iff_short
#print axioms orbit_iff_all
end LQG.Kinematics.PetalOrientation
