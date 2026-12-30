import LQG.Kinematics.TorusKnotBezout
import LQG.Kinematics.TrefoilImplicitCarrier
/-! Embed every primitive winding pair as an actual closed graph in R³
by stereographic projection. A globally defined equation identifies
exactly its support, including negative winding using conjugate powers.
The inverse phase is globally single-valued. -/
namespace LQG.Kinematics.Trefoil.TorusKnot
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def rawNat (z:Z R):Nat→Z R
  | 0=>Z.one
  | n+1=>z.mul (rawNat z n)
def rawInt (z:Z R):Int→Z R
  | .ofNat n=>rawNat z n
  | .negSucc n=>(rawNat z (n+1)).bar
theorem value_nat (p:Phase R) (n:Nat):(natPower p n).val=rawNat p.val n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change p.val.mul (natPower p n).val=p.val.mul (rawNat p.val n);rw [ih]
theorem value_int (p:Phase R) (z:Int):(deckPower p z).val=rawInt p.val z:=by
  cases z with
  | ofNat n=>exact value_nat _ _
  | negSucc n=>exact congrArg Z.bar (value_nat p (n+1))

def pairL (l r:R) (v:Phase R×Phase R):SpherePair R:=(Z.scale l v.1.val,Z.scale r v.2.val)
theorem torus_avoids_north {l r:R} (h:Radii l r) (v:Phase R×Phase R):0<1-(pairL l r v).2.im:=by
  have N:=v.2.property;dsimp [Z.norm] at N
  have sq:=OrderedRing.sq_nonneg (a:=v.2.val.re)
  have bound:v.2.val.im≤1:=by
    apply Classical.byContradiction;intro no
    have p:=OrderedRing.mul_pos (show 0<v.2.val.im-1 by grind) (show 0<v.2.val.im+1 by grind)
    grind
  have a:=h.below
  have pos:=OrderedRing.mul_nonneg (show 0≤r by have e:=h.right;grind) (show 0≤1-v.2.val.im by grind)
  change 0<1-r*v.2.val.im;grind
theorem actual_sphere {l r:R} (h:Radii l r) (v:Phase R×Phase R):
    (pairL l r v).1.norm+(pairL l r v).2.norm=1:=by
  dsimp only [pairL];rw [Z.scale_norm,Z.scale_norm,v.1.property,v.2.property]
  have e:=h.sphere;grind
def spacePoint (s:Slope) (l r:R) (t:Phase R):Space R:=project (pairL l r (winding s t))
private theorem scales (a:R) (nz:a≠0) (z:Z R):Z.scale a⁻¹ (Z.scale a z)=z ∧ Z.scale a (Z.scale a⁻¹ z)=z:=by
  have s:=Field.mul_inv_cancel nz
  constructor
  · rw [Z.scales,show a⁻¹*a=1 by grind,Z.scale_one]
  · rw [Z.scales,s,Z.scale_one]
theorem read_phase {l r:R} (h:Radii l r) (v:Phase R×Phase R):
    decode l r (project (pairL l r v))=(v.1.val,v.2.val):=by
  unfold decode;rw [unproject_right _ (actual_sphere h _) (by have n:=torus_avoids_north h v;grind)]
  exact Prod.ext (scales _ (by have e:=h.left;grind) _).1 (scales _ (by have e:=h.right;grind) _).1
theorem actual_injective {l r:R} (h:Radii l r) (s:Slope) {t u:Phase R} (z:spacePoint s l r t=spacePoint s l r u):t=u:=by
  have h' :=congrArg (decode l r) z
  unfold spacePoint at h';rw [read_phase h,read_phase h] at h'
  exact phase_injective s (Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h')))
def valid (s:Slope) (l r:R) (p:Space R):Prop:=let u:=decode l r p
  u.1.norm=1 ∧ u.2.norm=1 ∧ rawInt u.1 s.second=rawInt u.2 s.first
theorem true_image {l r:R} (h:Radii l r) (s:Slope) (p:Space R):
    valid s l r p ↔ ∃t:Phase R,spacePoint s l r t=p:=by
  constructor
  · rintro ⟨hz,hw,zc⟩
    let z:Phase R:=⟨(decode l r p).1,hz⟩
    let w:Phase R:=⟨(decode l r p).2,hw⟩
    have eq:slopeEq s (z,w):=Subtype.ext (by change (deckPower z s.second).val=(deckPower w s.first).val;rw [value_int,value_int];exact zc)
    obtain ⟨t,ht⟩:=(exact_phase s _).mp eq
    have back:pairL l r (z,w)=unproject p:=Prod.ext (scales _ (by have k:=h.left;grind) _).2 (scales _ (by have k:=h.right;grind) _).2
    exact ⟨t,by unfold spacePoint;rw [ht,back,unproject_left]⟩
  · rintro ⟨t,rfl⟩
    unfold valid spacePoint;rw [read_phase h]
    refine ⟨?_,?_,?_⟩
    · exact (winding s t).1.property
    · exact (winding s t).2.property
    · rw [←value_int,←value_int];exact congrArg Subtype.val (in_equation s t)

def equation (s:Slope) (l r:R) (p:Space R):R:=
  let q:=decode l r p;let x:=rawInt q.1 s.second;let y:=rawInt q.2 s.first
  let a:=q.1.norm-1;let b:=q.2.norm-1;let c:=x.re-y.re;let d:=x.im-y.im
  a*a+b*b+c*c+d*d
private theorem sqsplit (a b c d:R):a*a+b*b+c*c+d*d=0 ↔ a=0 ∧ b=0 ∧ c=0 ∧ d=0:=by
  have nn (a:R):0≤a*a:=by have h:=OrderedRing.sq_nonneg (a:=a);grind
  have z (a:R) (g:a*a=0):a=0:=by
    by_cases H:a=0;exact H
    have I:=Field.mul_inv_cancel H;grind
  constructor
  · intro e;have p:=nn a;have q:=nn b;have u:=nn c;have v:=nn d
    exact ⟨z _ (by grind),z _ (by grind),z _ (by grind),z _ (by grind)⟩
  · rintro ⟨a,b,c,d⟩;grind
theorem zero_eq (s:Slope) (l r:R) (p:Space R):equation s l r p=0 ↔ valid s l r p:=by
  unfold equation valid;dsimp only;rw [sqsplit]
  constructor
  · rintro ⟨a,b,c,d⟩;exact ⟨by grind,by grind,Z.ext (by grind) (by grind)⟩
  · rintro ⟨a,b,c⟩;rw [a,b,c];grind
#print axioms read_phase
#print axioms true_image
#print axioms zero_eq
end LQG.Kinematics.Trefoil.TorusKnot
