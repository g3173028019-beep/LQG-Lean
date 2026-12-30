import LQG.Kinematics.PolymerWilsonPrivateMarkerArc
/-! In the selected marked scalar/singlet-Wilson sector, count a
matched support once rather than infinitely many representatives of
its stabilizer. The resulting graph-orbit Gram is exactly the earlier
normalized Haar Gram for moving one or all of the marked returns.
The identity gives every actual match, so this needs no assumption
that arbitrary coordinate configurations can be carried to each other. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
open Lean.Grind Tetra
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.PetalOrientation.WilsonReference
open Copy (Z)
open Fund (Haar)
open LQG.Kinematics.Matter.Detours.Rig
open LQG.Kinematics.Polymer.Window.Weyl (one_site)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] [DecidableEq (V R)]
def baseline (_:Tip):Bool:=false
def changed (_:Tip):Bool:=true
theorem single_rule (q r:Pattern)(m:Option Tip):
 sameActive q r baseline (Copy.moved m) ↔ q=r ∧ Copy.mask q m=true:=by
 constructor
 · rintro ⟨eq,sel⟩;refine ⟨eq,?_⟩
   cases m with
   | none=>rfl
   | some p=>
    cases val:Copy.use q p
    · simp [Copy.mask,val]
    · have no:=sel p val;simp [baseline,Copy.moved] at no
 · rintro ⟨eq,mask⟩;refine ⟨eq,?_⟩;intro k on
   cases m with
   | none=>rfl
   | some p=>by_cases e:p=k
             · subst k;simp [Copy.mask,on] at mask
             · simp [baseline,Copy.moved,e]
theorem collective_rule (q r:Pattern):sameActive q r baseline changed ↔ q=r ∧ q=Copy.empty:=by
 constructor
 · rintro ⟨eq,p⟩;refine ⟨eq,?_⟩;apply use_ext
   intro i;cases e:Copy.use q i
   · cases i <;> rfl
   · have no:=p i e;contradiction
 · rintro ⟨rfl,rfl⟩;refine ⟨rfl,?_⟩;intro p;cases p <;> decide
noncomputable def orbitElement (allowed:Motion (V R)→Prop)(extra:V R→Prop)(q r:Pattern)(f g:Tip→Bool)(s:R):R:=by
 classical
 exact if matchesMatter allowed extra q r f g then s else 0
noncomputable def orbitPair (allowed:Motion (V R)→Prop)(extra:V R→Prop)(L:List Pattern)(f g:Tip→Bool)(z:Pattern→Z R):R:=
 fold L fun q=>fold L fun r=>orbitElement allowed extra q r f g (Copy.reProd (z q) (z r))
theorem counting_single (allowed:Motion (V R)→Prop)(id_ok:allowed (ident (V R)))(extra:V R→Prop)(off:∀k,¬extra (mark k))
 (M:Haar R)(j:Copy.Choice)(L:List Pattern)(u v:Tip→Spin R)(m:Option Tip)(z:Pattern→Z R):
 orbitPair allowed extra L baseline (Copy.moved m) z=Copy.packet M j m L u v z:=by
 classical
 unfold orbitPair Copy.packet;apply congr_fold;intro q h;apply congr_fold;intro r _
 unfold orbitElement
 rw [Copy.product_law]
 have a:=exact_orbit allowed id_ok extra off q r baseline (Copy.moved m)
 have e:matchesMatter allowed extra q r baseline (Copy.moved m) ↔
  (Copy.three m q r u v).all Copy.accept=true:=a.trans ((single_rule q r m).trans (Copy.basis_match m q r u v).symm)
 by_cases b:matchesMatter allowed extra q r baseline (Copy.moved m)
 · rw [if_pos b,if_pos (e.mp b)]
 · rw [if_neg b,if_neg (fun p=>b (e.mpr p))]
theorem counting_all (allowed:Motion (V R)→Prop)(id_ok:allowed (ident (V R)))(extra:V R→Prop)(off:∀k,¬extra (mark k))
 (M:Haar R)(j:Copy.Choice)(L:List Pattern)(u v:Tip→Spin R)(z:Pattern→Z R):
 orbitPair allowed extra L baseline changed z=Copy.allCopies M j L u v z:=by
 classical
 unfold orbitPair Copy.allCopies;apply congr_fold;intro q h;apply congr_fold;intro r _
 unfold orbitElement;rw [Copy.product_law]
 have a:=exact_orbit allowed id_ok extra off q r baseline changed
 have b:=collective_rule q r
 have e:matchesMatter allowed extra q r baseline changed ↔(Copy.full q r u v).all Copy.accept=true:=by
  rw [a,b,Copy.full_test];constructor <;> rintro ⟨h,k⟩ <;> constructor <;> grind
 by_cases ok:matchesMatter allowed extra q r baseline changed
 · rw [if_pos ok,if_pos (e.mp ok)]
 · rw [if_neg ok,if_neg (fun p=>ok (e.mpr p))]
#print axioms counting_single
#print axioms counting_all
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
