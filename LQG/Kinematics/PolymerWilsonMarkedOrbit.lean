import LQG.Kinematics.PolymerWilsonScalarTagBank
/-! Exact orbit classification of the marked two-routing family.
Necessity holds even for arbitrary spatial bijections; sufficiency
uses the identity, so it holds equally for analytic proper diffeos
preserving the physical boundary. This is not an absolute coordinate
measurement after averaging: all the data move together. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
open Lean.Grind Tetra
open LQG.Kinematics.PetalOrientation.WilsonReference
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] [DecidableEq (V R)]
def ident (X:Type):Motion X:=⟨id,id,fun _=>rfl,fun _=>rfl⟩
def sameActive (q r:Pattern)(f g:Tip→Bool):Prop:=q=r ∧ ∀p,Copy.use q p=true→f p=g p
def matchesMatter (allowed:Motion (V R)→Prop)(extra:V R→Prop)(q r:Pattern)(f g:Tip→Bool):Prop:=
 ∃H:Motion (V R),allowed H ∧ carry H (bank (mark (R:=R)))=bank mark ∧
  ∀x,support extra q f x ↔ support extra r g (H.go x)
theorem use_ext (q r:Pattern)(h:∀p,Copy.use q p=Copy.use r p):q=r:=by
 have a:=h .a;have b:=h .b;have c:=h .c
 cases q;cases r;dsimp [Copy.use] at a b c;grind
theorem split_bits (q r:Pattern)(f g:Tip→Bool)
 (tags:∀p b,(Copy.use q p=true ∧ f p=b) ↔ (Copy.use r p=true ∧ g p=b)):
 sameActive q r f g:=by
 have value:∀p,Copy.use q p=Copy.use r p:=by
  intro p;have a:=(tags p (f p)).mp;have b:=(tags p (g p)).mpr
  cases x:Copy.use q p <;> cases y:Copy.use r p <;> simp_all
 refine ⟨use_ext q r value,?_⟩;intro p h
 exact ((tags p (f p)).mp ⟨h,rfl⟩).2.symm
theorem rigid_signature (allowed:Motion (V R)→Prop)(extra:V R→Prop)(off:∀k,¬extra (mark k))
 (q r:Pattern)(f g:Tip→Bool)(m:matchesMatter allowed extra q r f g):sameActive q r f g:=by
 obtain ⟨H,ok,scalar,points⟩:=m
 have fixed:=fixes H mark tag_inj scalar
 apply split_bits;intro p b
 have e:=points (mark (p,b));rw [fixed,measured extra off,measured extra off] at e;exact e
theorem same_support (extra:V R→Prop)(q r:Pattern)(f g:Tip→Bool)(a:sameActive q r f g):
 ∀x,support extra q f x ↔ support extra r g x:=by
 obtain ⟨rfl,sel⟩:=a
 intro x;constructor
 · rintro (k|⟨p,h,z⟩)
   · exact Or.inl k
   · exact Or.inr ⟨p,h,by rw [←sel p h];exact z⟩
 · rintro (k|⟨p,h,z⟩)
   · exact Or.inl k
   · exact Or.inr ⟨p,h,by rw [sel p h];exact z⟩
theorem exact_orbit (allowed:Motion (V R)→Prop)(id_ok:allowed (ident (V R)))
 (extra:V R→Prop)(off:∀k,¬extra (mark k))(q r:Pattern)(f g:Tip→Bool):
 matchesMatter allowed extra q r f g ↔ sameActive q r f g:=by
 constructor
 · exact rigid_signature _ _ off _ _ _ _
 · intro h;refine ⟨ident _,id_ok,?_,same_support _ _ _ _ _ h⟩;apply Charge.ext;intro x;rfl
def referenceValue (z:Tip→Bool→R)(q:Pattern)(f:Tip→Bool):R:=
 (if q.a then z .a (f .a) else 1)*(if q.b then z .b (f .b) else 1)*(if q.c then z .c (f .c) else 1)
theorem same_wave (z:Tip→Bool→R)(q r:Pattern)(f g:Tip→Bool)(h:sameActive q r f g):
 referenceValue z q f=referenceValue z r g:=by
 obtain ⟨rfl,use⟩:=h
 have atSite (p:Tip):(if Copy.use q p then z p (f p) else 1)=(if Copy.use q p then z p (g p) else 1):=by
  cases b:Copy.use q p
  · simp
  · simp [use p b]
 have mult {a b c d:R}(u:a=b)(v:c=d):a*c=b*d:=by rw [u,v]
 exact mult (mult (atSite .a) (atSite .b)) (atSite .c)
#print axioms exact_orbit
#print axioms same_wave
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
