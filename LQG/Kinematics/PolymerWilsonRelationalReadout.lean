import LQG.Kinematics.PolymerWilsonMarkedCosets
/-! An explicitly coordinate-free readout on joint scalar/geometry
orbits: does the gravitational support contain a point carrying the
specified scalar momentum? This yields a bona fide invariant finite-
sector area/readout on the spatially averaged states, without treating
two bare diffeomorphic curves as physically distinguishable. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
open Lean.Grind Tetra
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.PetalOrientation.WilsonReference
open Fund (Haar)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] [DecidableEq (V R)]
def inGeometry {X:Type}(D:Datum X)(k:Tag):Prop:=∃x,D.rods.atSite x=number k ∧ D.graph x
theorem invariant {X:Type}(F:Motion X)(D:Datum X)(k:Tag):inGeometry (transported F D) k ↔ inGeometry D k:=by
 constructor
 · rintro ⟨x,c,g⟩;exact ⟨F.back x,c,g⟩
 · rintro ⟨x,c,g⟩;refine ⟨F.go x,?_,?_⟩
   · change D.rods.atSite (F.back (F.go x))=number k;rw [F.left];exact c
   · change D.graph (F.back (F.go x));rw [F.left];exact g
theorem what_it_reads (extra:V R→Prop)(off:∀k,¬extra (mark k))(q:Pattern)(f:Tip→Bool)(k:Tag):
 inGeometry (start extra q f) k ↔ Copy.use q k.1=true ∧ f k.1=k.2:=by
 rw [←measured extra off q f k]
 constructor
 · rintro ⟨x,h,g⟩;have e:=(only mark tag_inj k x).mp h;subst x;exact g
 · intro h;exact ⟨mark k,common mark tag_inj k,h⟩
def tracked {X:Type}(D:Datum X)(p:Tip):Prop:=inGeometry D (p,false) ∨ inGeometry D (p,true)
noncomputable def areaRead {X:Type}(D:Datum X)(w:R):R:=by
 classical
 exact (if tracked D .a then w else 0)+(if tracked D .b then w else 0)+(if tracked D .c then w else 0)
theorem read_covariant {X:Type}(F:Motion X)(D:Datum X)(w:R):
 areaRead (transported F D) w=areaRead D w:=by
 classical
 have e (i:Tip):tracked (transported F D) i ↔ tracked D i:=by simp only [tracked,invariant]
 simp only [areaRead,e]
theorem read_true (extra:V R→Prop)(off:∀k,¬extra (mark k))(q:Pattern)(f:Tip→Bool)(w:R):
 areaRead (start extra q f) w=Copy.expense w q:=by
 classical
 have e (p:Tip):tracked (start extra q f) p ↔ Copy.use q p=true:=by
  simp only [tracked,what_it_reads extra off];cases u:f p <;> simp
 simp only [areaRead,e,Copy.use,Copy.expense,Copy.mark]
theorem orbit_budget (allowed:Motion (V R)→Prop)(id_ok:allowed (ident (V R)))(extra:V R→Prop)(off:∀k,¬extra (mark k))
 (M:Haar R)(j:Copy.Choice)(L:List Pattern)(nd:L.Nodup)(u v:Tip→Spin R)(z:Pattern→Copy.Z R)(w:R):
 let C:=fun p=>orbitPair allowed extra L baseline (Copy.moved p) z
 Copy.energy w L z+w*(C (some .a)+C (some .b)+C (some .c))=3*w*C none:=by
 dsimp only;simp only [counting_single allowed id_ok extra off M j L u v];exact Copy.observed_budget M j L nd u v z w
theorem orbit_W (allowed:Motion (V R)→Prop)(id_ok:allowed (ident (V R)))(extra:V R→Prop)(off:∀k,¬extra (mark k))
 (M:Haar R)(j:Copy.Choice)(u v:Tip→Spin R)(z:Copy.Z R)(w:R)(one:3*Copy.coefNorm z=1):
 orbitPair allowed extra Copy.unitMarks baseline changed (fun _=>z)=0 ∧
 (∀p,3*orbitPair allowed extra Copy.unitMarks baseline (Copy.moved (some p)) (fun _=>z)=2) ∧
 Copy.energy w Copy.unitMarks (fun _=>z)=w:=by
 rw [counting_all allowed id_ok extra off M j _ u v]
 have a:=Copy.one_superposition M j u v z w one
 exact ⟨a.2.2.1,fun p=>by rw [counting_single allowed id_ok extra off M j _ u v];exact a.2.1 p,a.2.2.2⟩
#print axioms invariant
#print axioms read_covariant
#print axioms orbit_budget
#print axioms orbit_W
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
