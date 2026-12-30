import LQG.Kinematics.FourContactSignedProjection
/-! Topological upper bound without assuming an integer covering lift.
A rational quarter arc from j to its next neighbour avoids the other
two marked phases. If their images were antipodal, one coordinate of
the image would have opposite signs at the endpoints; by the ordinary
intermediate-value property it must meet a different marked phase.
Hence every injective continuous phase map permuting the four sites
preserves their cyclic adjacency, forcing D4 rather than S4. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.Arcs
open Lean.Grind ClosedCarrier ClosedCarrier.Laws DeckStabilizer
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def opposite:Mark→Mark | .E=>.W | .N=>.S | .W=>.E | .S=>.N
def arc (j:Mark) (t:R):Phase R:=phase j*base t
theorem start (j:Mark):arc (R:=R) j 0=phase j:=by
  exact group_through _
theorem finish (j:Mark):arc (R:=R) j 1=phase (next j):=by
  have div:=Field.mul_inv_cancel (a:=(2:R)) (by grind)
  have at1:base (1:R)=phase .N:=by
    apply Subtype.ext;apply Z.ext <;> dsimp [base,reChart,imChart,phase,axes] <;> grind
  unfold arc;rw [at1,comm,quarter]
private theorem plusminus (x:R) (h:x*x=1):x=1 ∨ x= -1:=by
  by_cases e:x=1;exact .inl e
  have d:=Field.mul_inv_cancel (a:=x-1) (by grind);right;grind
private theorem re_zero (p:Phase R) (eq:p.val.re=0):p=phase .N ∨ p=phase .S:=by
  have n:=p.property;dsimp [Z.norm] at n
  rcases plusminus p.val.im (by grind) with h|h
  · exact .inl (Subtype.ext (Z.ext eq h))
  · exact .inr (Subtype.ext (Z.ext eq h))
private theorem im_zero (p:Phase R) (eq:p.val.im=0):p=phase .E ∨ p=phase .W:=by
  have n:=p.property;dsimp [Z.norm] at n
  rcases plusminus p.val.re (by grind) with h|h
  · exact .inl (Subtype.ext (Z.ext h eq))
  · exact .inr (Subtype.ext (Z.ext h eq))
theorem avoids (j k:Mark) (t:R) (a:0≤t) (b:t≤1) (hit:arc j t=phase k):k=j ∨ k=next j:=by
  have n0:0<1+t*t:=by have sq:=OrderedRing.sq_nonneg (a:=t);grind
  have n:=Field.mul_inv_cancel (a:=1+t*t) (by grind)
  have sq:=OrderedRing.mul_nonneg (show 0≤1-t by grind) (show 0≤1+t by grind)
  have num:0≤1-t*t:=by grind
  have re:0≤(base t).val.re:=by
    have den:0≤(1+t*t)⁻¹:=by
      apply Classical.byContradiction;intro bad
      have n:=OrderedRing.mul_pos n0 (show 0< -(1+t*t)⁻¹ by grind);grind
    exact OrderedRing.mul_nonneg num den
  have im:0≤(base t).val.im:=by
    apply Classical.byContradiction;intro bad
    have q:imChart t*(1+t*t)=2*t:=by dsimp [imChart];grind
    have neg:0 < -(imChart t):=by change ¬0≤imChart t at bad;grind
    have z:=OrderedRing.mul_pos neg n0;grind
  have v:=congrArg (fun x:Phase R=>x.val.re) hit;have w:=congrArg (fun x:Phase R=>x.val.im) hit
  change ((axes j).mul (base t).val).re=(axes k).re at v
  change ((axes j).mul (base t).val).im=(axes k).im at w
  cases j <;> cases k <;> (first | decide | dsimp [axes,Z.mul] at v w;grind)
def crosses (c:R→R):Prop:=c 0*c 1<0 → ∃t,0≤t ∧ t≤1 ∧ c t=0
/-- For real continuous F these coordinate tests are the ordinary IVT,
not a topological regularity condition on the connection samples. -/
def IV (F:Phase R→Phase R):Prop:=∀j,crosses (fun t=>(F (arc j t)).val.re) ∧ crosses (fun t=>(F (arc j t)).val.im)
private theorem other_axis (a:Mark) {p:Phase R} (eq:match a with
    | .E|.W=>p.val.re=0 | .N|.S=>p.val.im=0):
    ∃k,p=phase k ∧ k≠a ∧ k≠opposite a:=by
  cases a
  · rcases re_zero p eq with h|h
    · exact ⟨.N,h,by decide,by decide⟩
    · exact ⟨.S,h,by decide,by decide⟩
  · rcases im_zero p eq with h|h
    · exact ⟨.E,h,by decide,by decide⟩
    · exact ⟨.W,h,by decide,by decide⟩
  · rcases re_zero p eq with h|h
    · exact ⟨.N,h,by decide,by decide⟩
    · exact ⟨.S,h,by decide,by decide⟩
  · rcases im_zero p eq with h|h
    · exact ⟨.E,h,by decide,by decide⟩
    · exact ⟨.W,h,by decide,by decide⟩
theorem no_opposite (F:Phase R→Phase R) (inj:∀x y,F x=F y→x=y) (v:IV F)
    (f:Mark→Mark) (onto:∀k,∃j,f j=k) (keeps:∀k,F (phase k)=phase (f k)) (j:Mark):
    f (next j)≠opposite (f j):=by
  intro falseAdj
  let c (t:R):R:=match f j with | .E|.W=>(F (arc j t)).val.re | .N|.S=>(F (arc j t)).val.im
  have iv:crosses c:=by
    unfold c;cases f j <;> first | exact (v j).1 | exact (v j).2
  have ends:c 0*c 1<0:=by
    dsimp [c];rw [start,finish,keeps,keeps,falseAdj];cases f j <;> dsimp [phase,axes,opposite] <;> grind
  obtain ⟨t,lo,hi,at0⟩:=iv ends
  have align:match f j with | .E|.W=>(F (arc j t)).val.re=0 | .N|.S=>(F (arc j t)).val.im=0:=by
    cases h:f j <;> simpa only [c,h] using at0
  obtain ⟨k,eq,ne1,ne2⟩:=other_axis (f j) align
  obtain ⟨u,s⟩:=onto k
  have back:=inj _ _ (eq.trans ((keeps u).trans (congrArg phase s)).symm)
  rcases avoids j u t lo hi back with q|q
  · exact ne1 (s.symm.trans (congrArg f q))
  · exact ne2 (s.symm.trans ((congrArg f q).trans falseAdj))
#print axioms avoids
#print axioms no_opposite
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.Arcs
