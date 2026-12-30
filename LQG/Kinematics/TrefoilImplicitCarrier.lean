import LQG.Kinematics.TrefoilSpatialChart
/-! A globally defined real rational cut whose zero set is EXACTLY the
spatial (3,2) torus-knot parametrization. The curve, including arbitrarily
many meridional windings, has a globally unique circular phase. The
defining cut extends to all of spatial R³; it need not be a submersion. -/
namespace LQG.Kinematics.Trefoil
universe u
open Lean.Grind
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure Radii (l r:R):Prop where
  left:0<l
  right:0<r
  below:r<1
  sphere:l*l+r*r=1
theorem standard:Radii (3*(5:R)⁻¹) (4*(5:R)⁻¹):=by
  have p:0<(5:R)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have u:=Field.mul_inv_cancel (a:=(5:R)) (by grind)
  constructor <;> grind

def lift (l r:R) (t:Phase R):SpherePair R:=(Z.scale l (cube t).val,Z.scale r (square t).val)
def knot (l r:R) (t:Phase R):Space R:=project (lift l r t)
theorem lift_on {l r:R} (h:Radii l r) (t:Phase R):(lift l r t).1.norm+(lift l r t).2.norm=1:=by
  change (Z.scale l (cube t).val).norm+(Z.scale r (square t).val).norm=1
  rw [Z.scale_norm,Z.scale_norm,(cube t).property,(square t).property];have n:=h.sphere;grind
private theorem imag_bound (t:Phase R):t.val.im≤1:=by
  have n:=t.property;dsimp [Z.norm] at n
  have q:=OrderedRing.sq_nonneg (a:=t.val.re)
  apply Classical.byContradiction;intro no
  have pos:=OrderedRing.mul_pos (show 0<t.val.im-1 by grind) (show 0<t.val.im+1 by grind)
  grind
theorem lift_not_pole {l r:R} (h:Radii l r) (t:Phase R):0<1-(lift l r t).2.im:=by
  have a:=imag_bound (square t)
  have b:=OrderedRing.mul_nonneg (show 0≤r by have hh:=h.right;grind) (show 0≤1-(square t).val.im by grind)
  have c:=h.below
  change 0<1-r*(square t).val.im;grind
theorem spatial_read {l r:R} (h:Radii l r) (t:Phase R):unproject (knot l r t)=lift l r t:=
  unproject_right _ (lift_on h t) (by have z:=lift_not_pole h t;grind)
def decode (l r:R) (p:Space R):SpherePair R:=
  (Z.scale l⁻¹ (unproject p).1,Z.scale r⁻¹ (unproject p).2)
private theorem scaleback (l:R) (n:l≠0) (q:Z R):Z.scale l⁻¹ (Z.scale l q)=q ∧ Z.scale l (Z.scale l⁻¹ q)=q:=by
  have s:=Field.mul_inv_cancel n
  constructor
  · rw [Z.scales,show l⁻¹*l=1 by grind,Z.scale_one]
  · rw [Z.scales,s,Z.scale_one]
theorem decoded {l r:R} (h:Radii l r) (t:Phase R):decode l r (knot l r t)=((cube t).val,(square t).val):=by
  dsimp only [decode];rw [spatial_read h]
  exact Prod.ext (scaleback l (by have a:=h.left;grind) _).1 (scaleback r (by have a:=h.right;grind) _).1
theorem embedded {l r:R} (h:Radii l r) {s t:Phase R} (e:knot l r s=knot l r t):s=t:=by
  have v:=congrArg (decode l r) e
  rw [decoded h,decoded h] at v
  exact injective (Prod.ext (Subtype.ext (congrArg Prod.fst v)) (Subtype.ext (congrArg Prod.snd v)))

def isKnot (l r:R) (p:Space R):Prop:=
  let q:=decode l r p;q.1.norm=1 ∧ q.2.norm=1 ∧ q.1.mul q.1=(q.2.mul q.2).mul q.2
theorem exact_support {l r:R} (h:Radii l r) (p:Space R):isKnot l r p ↔ ∃t:Phase R,knot l r t=p:=by
  constructor
  · rintro ⟨a,b,c⟩
    let A:Phase R:=⟨(decode l r p).1,a⟩;let B:Phase R:=⟨(decode l r p).2,b⟩
    have hl:linked (A,B):=Subtype.ext c
    obtain ⟨t,e⟩:=(parametrizes (A,B)).mpr hl
    have ea:(cube t).val=(decode l r p).1:=congrArg (fun z:Phase R×Phase R=>z.1.val) e
    have eb:(square t).val=(decode l r p).2:=congrArg (fun z:Phase R×Phase R=>z.2.val) e
    have eq:lift l r t=unproject p:=by
      apply Prod.ext
      · change Z.scale l (cube t).val=_;rw [ea];exact (scaleback l (by have hh:=h.left;grind) _).2
      · change Z.scale r (square t).val=_;rw [eb];exact (scaleback r (by have hh:=h.right;grind) _).2
    exact ⟨t,(congrArg project eq).trans (unproject_left p)⟩
  · rintro ⟨t,rfl⟩;unfold isKnot;rw [decoded h]
    exact ⟨(cube t).property,(square t).property,congrArg Subtype.val (lies t)⟩

def cut (l r:R) (p:Space R):R:=
  let q:=decode l r p;let A:=q.1.mul q.1;let B:=(q.2.mul q.2).mul q.2
  let a:=q.1.norm-1;let b:=q.2.norm-1;let c:=A.re-B.re;let d:=A.im-B.im
  a*a+b*b+c*c+d*d
private theorem zero_sq (a b c d:R):a*a+b*b+c*c+d*d=0 ↔ a=0 ∧ b=0 ∧ c=0 ∧ d=0:=by
  have n (s:R):0≤s*s:=by have a:=OrderedRing.sq_nonneg (a:=s);grind
  have each (s:R) (q:s*s=0):s=0:=by
    by_cases h:s=0;exact h
    have i:=Field.mul_inv_cancel h;grind
  constructor
  · intro h;exact ⟨each _ (by have i:=n b;have j:=n c;have k:=n d;have l:=n a;grind),
      each _ (by have i:=n b;have j:=n c;have k:=n d;have l:=n a;grind),
      each _ (by have i:=n b;have j:=n c;have k:=n d;have l:=n a;grind),
      each _ (by have i:=n b;have j:=n c;have k:=n d;have l:=n a;grind)⟩
  · rintro ⟨h,i,j,k⟩;grind
theorem cut_iff (l r:R) (p:Space R):cut l r p=0 ↔ isKnot l r p:=by
  unfold cut;dsimp only;rw [zero_sq];unfold isKnot;dsimp only
  constructor
  · rintro ⟨a,b,c,d⟩;exact ⟨by grind,by grind,Z.ext (by grind) (by grind)⟩
  · rintro ⟨a,b,c⟩;rw [a,b,c];grind
#print axioms decoded
#print axioms embedded
#print axioms exact_support
#print axioms cut_iff
end LQG.Kinematics.Trefoil
