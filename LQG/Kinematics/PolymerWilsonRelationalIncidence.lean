import LQG.Kinematics.PolymerWilsonMovedSubarc
import LQG.Kinematics.PolymerWilsonOptimalReferences
/-! Six explicit distinct locations of actual scalar polymer charges:
one comparison tag on each of the two possible returns of each
northern Wilson digon. An arbitrary coordinate change carries tags
and graph together; relative point-in-support cannot be faked. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
open Lean.Grind Tetra
open LQG.Kinematics.PetalOrientation.WilsonReference
abbrev Tip:=Flux.Port
abbrev Pattern:=Copy.Pattern
abbrev Tag:=Tip×Bool
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def bow (R:Type)[Field R]:Bool→R | false=>1 | true=>(2:R)⁻¹
def time (R:Type)[Field R]:R:=(4:R)⁻¹
def mark (k:Tag):V R:=arc (Flux.north k.1) (bow R k.2) (time R)
theorem windows (b:Bool):0<bow R b ∧ bow R b≤1 ∧ 0<time R ∧ time R<1:=by
 have h:=Field.mul_inv_cancel (show (2:R)≠0 by grind)
 have u:=Field.mul_inv_cancel (show (4:R)≠0 by grind)
 cases b <;> dsimp [bow,time] <;> grind
theorem bow_inj (b c:Bool)(h:bow R b=bow R c):b=c:=by
 have i:=Field.mul_inv_cancel (show (2:R)≠0 by grind);cases b <;> cases c <;> dsimp [bow] at h <;> grind
theorem tip_inj (p q:Tip)(h:Flux.north p=Flux.north q):p=q:=by
 cases p <;> cases q <;> first | rfl | contradiction
theorem hit_unique (k:Tag)(p:Tip)(b:Bool)(v:R)(v0:0<v)(v1:v<1)(eq:mark k=arc (Flux.north p) (bow R b) v):
 k.1=p ∧ k.2=b:=by
 have w:=windows (R:=R) k.2;have t:=windows (R:=R) b
 obtain ⟨a1,b1,_⟩:=positive (bow R k.2) (time R) w.1 w.2.1 w.2.2.1 w.2.2.2
 obtain ⟨a2,b2,_⟩:=positive (bow R b) v t.1 t.2.1 v0 v1
 have bonds:=distinct_cones (Flux.north k.1) (Flux.north p) _ _ _ _ a1 b1 a2 b2 eq
 have pk:=tip_inj _ _ bonds;subst p;unfold mark at eq
 exact ⟨rfl,bow_inj _ _ (same_curve _ _ _ _ _ w.2.2.1 w.2.2.2 eq).2⟩
theorem tag_inj (k l:Tag)(h:mark (R:=R) k=mark l):k=l:=by
 have w:=windows (R:=R) l.2;obtain ⟨a,b⟩:=hit_unique k l.1 l.2 _ w.2.2.1 w.2.2.2 h
 exact Prod.ext a b
theorem inside (k:Tag)(s:Side)(n:Bool):linearFacet s n (mark k:V R)<1:=by
 have w:=windows (R:=R) k.2;exact interior _ _ _ _ _ w.1 w.2.1 w.2.2.1 w.2.2.2
def support (extra:V R→Prop)(q:Pattern)(placement:Tip→Bool)(x:V R):Prop:=
 extra x ∨ ∃p,Copy.use q p=true ∧ ((∃t:R,0≤t ∧ t≤1 ∧ x=arc (Flux.north p) 0 t) ∨
    ∃t:R,0<t ∧ t<1 ∧ x=arc (Flux.north p) (bow R (placement p)) t)
theorem measured (extra:V R→Prop)(off:∀k,¬extra (mark k))(q:Pattern)(p:Tip→Bool)(k:Tag):
 support extra q p (mark k) ↔ Copy.use q k.1=true ∧ p k.1=k.2:=by
 constructor
 · intro hit;rcases hit with other|⟨c,h,u⟩
   · exact False.elim (off k other)
   · rcases u with ⟨t,_,_,z⟩|⟨t,t0,t1,z⟩
     · have a:=inside (R:=R) k (face (Flux.north c)).1 (face (Flux.north c)).2
       rw [z,boundary] at a;grind
     · obtain ⟨a,b⟩:=hit_unique k c (p c) t t0 t1 z
       subst c;exact ⟨h,b.symm⟩
 · rintro ⟨on,e⟩;have w:=windows (R:=R) k.2
   exact Or.inr ⟨k.1,on,Or.inr ⟨time R,w.2.2.1,w.2.2.2,by rw [e];rfl⟩⟩
#print axioms tag_inj
#print axioms measured
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
