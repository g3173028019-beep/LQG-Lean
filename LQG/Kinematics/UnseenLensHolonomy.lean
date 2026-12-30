import LQG.Kinematics.EmbeddedTwoCircleLens
/-! Surjectivity and a sharp failure of "classify the two component circles
independently". Every triple (A,B,D) of group elements is realized on the two
ENTIRE supports by genuine multiplicative transports. In particular the
extra mixed loop D is completely unconstrained by the two single-circle
gauge classes. This is independence of possible values, not a probabilistic
independence statement. -/
namespace LQG.Kinematics.ClosedCarrier.Gluing.Lens.MeetsTwice
universe u w z
open Laws
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
variable {P:Type w} {S:Atlas.{0,w,z} Bool P} (T:MeetsTwice S)
theorem sites_differ (i:Bool):T.u i≠T.v i:=by
  intro eq;cases i with
  | false=>exact T.distinct (congrArg _ eq)
  | true=>exact T.distinct (T.shared_u.trans ((congrArg _ eq).trans T.shared_v.symm))
private noncomputable def labelling (A:Pair G) (c:Bool) (i:S.Phase c):G:=by
  classical
  exact if i=T.v c then A.toV c else 1
private theorem at_start (A:Pair G) (c:Bool):labelling T A c (T.u c)=1:=by
  classical
  simp only [labelling,if_neg (T.sites_differ c)]
private theorem at_end (A:Pair G) (c:Bool):labelling T A c (T.v c)=A.toV c:=by
  classical
  simp [labelling]
noncomputable def extend (A:Pair G):Fields (G:=G) S:=
  fun c=>Field.fromFrames (labelling T A c) (A.cycle c)
theorem extract_extend (A:Pair G):T.sample (T.extend A)=A:=by
  have m (c:Bool):(T.sample (T.extend A)).cycle c=A.cycle c:=by
    change (labelling T A c (T.u c))⁻¹*deckPower (A.cycle c) 1*labelling T A c (T.u c)=_
    rw [at_start,power_one,inv_unit,unitL,unitR]
  have r (c:Bool):(T.sample (T.extend A)).toV c=A.toV c:=by
    change (labelling T A c (T.u c))⁻¹*deckPower (A.cycle c) 0*labelling T A c (T.v c)=_
    rw [at_start,at_end,power_zero,inv_unit,unitL,unitL]
  have eq (X Y:Pair G) (m:X.cycle=Y.cycle) (r:X.toV=Y.toV):X=Y:=by cases X;cases Y;congr
  exact eq _ _ (funext m) (funext r)
theorem all_triples (p q r:G):∃F:Fields (G:=G) S,
    (T.sample F).based .first=p ∧ (T.sample F).based .second=q ∧ (T.sample F).based .lens=r:=by
  refine ⟨T.extend (realize p q r),?_⟩;rw [T.extract_extend];exact realize_three ..
theorem identical_separately (r s:G) (i:Bool):
    ((T.extend (realize (1:G) 1 r)) i).GaugeEq ((T.extend (realize 1 1 s)) i):=by
  let X:=T.extend (realize (1:G) 1 r)
  let Y:=T.extend (realize (1:G) 1 s)
  have mono (t:G):((T.extend (realize (1:G) 1 t)) i).monodromy (T.u i)=1:=by
    change (T.sample (T.extend (realize (1:G) 1 t))).cycle i=1
    rw [extract_extend];cases i <;> rfl
  apply ((X i).gauge_class (Y i) (T.u i)).mpr
  exact ⟨1,by dsimp [X,Y];rw [mono,mono,inv_unit,unitL,unitL]⟩
theorem lens_conjugacy (r s:G):
    Spatial S (T.extend (realize (1:G) 1 r)) (T.extend (realize 1 1 s)) ↔ ∃h:G,s=h*r*h⁻¹:=by
  rw [T.whole_quotient,T.extract_extend,T.extract_extend]
  constructor
  · rintro ⟨h,all⟩;have v:=all .lens;rw [(realize_three ..).2.2,(realize_three ..).2.2] at v;exact ⟨h,v⟩
  · rintro ⟨h,e⟩;refine ⟨h,?_⟩;intro q;cases q with
    | first=>simp only [(realize_three ..).1,unitR,inverseR]
    | second=>simp only [(realize_three ..).2.1,unitR,inverseR]
    | lens=>simp only [(realize_three ..).2.2];exact e
#print axioms all_triples
#print axioms identical_separately
#print axioms lens_conjugacy
end LQG.Kinematics.ClosedCarrier.Gluing.Lens.MeetsTwice
