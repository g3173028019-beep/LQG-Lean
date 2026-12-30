import LQG.Kinematics.AnalyticMeshCoarseObserverPivots
import Init.Data.Nat.Coprime
/-! The fine southwest anchors omitted by the relative Haar chart form
an EXACT gcd(n,m)×gcd(n,m) finite grid, not O(n) strips. Construct both
coordinate maps; for coprime sampling resolutions a single face suffices. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.CommonGrid.Observer
variable {n m:Nat}
def pitchN (n m:Nat):Nat:=n/(n.gcd m)
theorem width (n m:Nat):pitchN n m*(n.gcd m)=n:=Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
theorem positive (hn:0<n)(m:Nat):0<pitchN n m:=
 Nat.div_pos (Nat.gcd_le_left m hn) (Nat.gcd_pos_of_pos_left m hn)
theorem aligned (hn:0<n)(m i:Nat):line n m i ↔ pitchN n m∣i:=by
 let d:=n.gcd m;let x:=pitchN n m;let y:=m/d
 have dpos:0<d:=Nat.gcd_pos_of_pos_left m hn
 have xn:x*d=n:=width n m
 have ym:y*d=m:=Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
 have rel:Nat.Coprime x y:=Nat.coprime_div_gcd_div_gcd dpos
 constructor
 · rintro ⟨a,e⟩;apply rel.dvd_of_dvd_mul_right
   refine ⟨a,?_⟩;apply Nat.eq_of_mul_eq_mul_right dpos
   calc (i*y)*d=i*m:=by rw [Nat.mul_assoc,ym]
        _=a*n:=e
        _=(x*a)*d:=by rw [Nat.mul_comm x a,Nat.mul_assoc,xn]
 · rintro ⟨r,e⟩;refine ⟨r*y,?_⟩
   change i=x*r at e
   rw [e,←ym,←xn];ac_rfl
abbrev Count (n m:Nat):=Fin (n.gcd m)
abbrev Aligned (n m:Nat):={i:Fin n//line n m i.val}
def encode (hn:0<n)(m:Nat)(j:Count n m):Aligned n m:=
 ⟨⟨j.val*pitchN n m,by
       calc j.val*pitchN n m<(n.gcd m)*pitchN n m:=Nat.mul_lt_mul_of_pos_right j.isLt (positive hn m)
            _=n:=by rw [Nat.mul_comm,width]⟩,
  (aligned hn m _).2 ⟨j.val,Nat.mul_comm ..⟩⟩
def decode (hn:0<n)(m:Nat)(i:Aligned n m):Count n m:=
 ⟨i.val.val/pitchN n m,by
   apply Nat.lt_of_mul_lt_mul_right (a:=pitchN n m)
   rw [Nat.div_mul_cancel ((aligned hn m _).1 i.property),Nat.mul_comm,width];exact i.val.isLt⟩
theorem encode_decode (hn:0<n)(m:Nat)(i:Aligned n m):encode hn m (decode hn m i)=i:=by
 apply Subtype.ext;apply Fin.ext;exact Nat.div_mul_cancel ((aligned hn m _).1 i.property)
theorem decode_encode (hn:0<n)(m:Nat)(j:Count n m):decode hn m (encode hn m j)=j:=by
 apply Fin.ext;exact Nat.mul_div_cancel _ (positive hn m)
abbrev Anchor (n m:Nat):={f:Grid.Faces n//¬good m f}
theorem anchor_iff {f:Grid.Faces n}:¬good m f ↔ line n m f.1.val ∧ line n m f.2.val:=by
 unfold good;constructor
 · intro bad;exact ⟨Classical.byContradiction (fun notX=>bad (.inl notX)),Classical.byContradiction (fun notY=>bad (.inr notY))⟩
 · rintro ⟨x,y⟩ (a|b);exact a x;exact b y
def anchors (hn:0<n)(m:Nat)(u:Count n m×Count n m):Anchor n m:=
 let x:=encode hn m u.1;let y:=encode hn m u.2
 ⟨(x.val,y.val),anchor_iff.mpr ⟨x.property,y.property⟩⟩
def slots (hn:0<n)(m:Nat)(f:Anchor n m):Count n m×Count n m:=
 (decode hn m ⟨f.val.1,(anchor_iff.mp f.property).1⟩,decode hn m ⟨f.val.2,(anchor_iff.mp f.property).2⟩)
theorem anchors_slots (hn:0<n)(m:Nat)(f:Anchor n m):anchors hn m (slots hn m f)=f:=by
 apply Subtype.ext;apply Prod.ext
 · exact congrArg Subtype.val (encode_decode hn m ⟨f.val.1,(anchor_iff.mp f.property).1⟩)
 · exact congrArg Subtype.val (encode_decode hn m ⟨f.val.2,(anchor_iff.mp f.property).2⟩)
theorem slots_anchors (hn:0<n)(m:Nat)(z:Count n m×Count n m):slots hn m (anchors hn m z)=z:=
 Prod.ext (decode_encode hn m z.1) (decode_encode hn m z.2)
#print axioms aligned
#print axioms anchors_slots
#print axioms slots_anchors
end LQG.Kinematics.AnalyticMesh.FaceElimination.CommonGrid.Observer
