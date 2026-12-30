import LQG.Kinematics.TorusSlopeIntersection
import LQG.Kinematics.SharedKnotFreeLenses
/-! Full orbit measurements for the graph union of two nonparallel torus
winding knots on one embedded spatial torus. Besides both loop monodromies,
one independent lens is required for each nontrivial torsion phase cut out
by det(a,b). No one independently chosen rotation for each circle is used. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection
open Lean.Grind ClosedCarrier ClosedCarrier.Laws ClosedCarrier.Gluing CommonCycles
universe u v
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def curves (l r:R) (a b:Slope) (side:Bool) (p:Space R):Prop:=equation (if side then b else a) l r p=0
abbrev Roots (a b:Slope):={t:Phase R // deckPower t (det a b)=1}
private theorem unit_power (z:Int):deckPower (1:Phase R) z=1:=
  steps_determine 1 (f:=deckPower 1) (h:=fun _=>1) rfl (power_step 1) (fun _=>(unitR _).symm) z
def seam (a b:Slope):Roots (R:=R) a b:=⟨1,unit_power _⟩
variable {l r:R} (h:Radii l r) (a b:Slope)
def touch (t:Roots (R:=R) a b):Hit (curves l r a b):=by
  refine ⟨spacePoint a l r t.val,?_,?_⟩
  · exact (zero_eq ..).mpr ((true_image h a _).mpr ⟨t.val,rfl⟩)
  · exact (zero_eq ..).mpr ((true_image h b _).mpr ((same_site h a b t.val).mpr t.property))
theorem touch_inj {t s:Roots (R:=R) a b} (e:touch h a b t=touch h a b s):t=s:=
  Subtype.ext (actual_injective h a (congrArg Subtype.val e))
theorem all_touches (p:Hit (curves l r a b)):∃t:Roots (R:=R) a b,touch h a b t=p:=by
  obtain ⟨t,e⟩:=(true_image h a p.val).mp ((zero_eq a l r p.val).mp p.property.1)
  obtain ⟨q,f⟩:=(true_image h b p.val).mp ((zero_eq b l r p.val).mp p.property.2)
  have pass:deckPower t (det a b)=1:=(same_site h a b t).mp ⟨q,f.trans e.symm⟩
  exact ⟨⟨t,pass⟩,Subtype.ext e⟩
noncomputable def cutPhase (p:Hit (curves l r a b)):Roots (R:=R) a b:=Classical.choose (all_touches h a b p)
theorem phase_read (p:Hit (curves l r a b)):touch h a b (cutPhase h a b p)=p:=Classical.choose_spec (all_touches h a b p)
theorem point_read (t:Roots (R:=R) a b):cutPhase h a b (touch h a b t)=t:=touch_inj h a b (phase_read h a b _)

variable {G:Type v} [One G] [Mul G] [Inv G] [Laws G]
abbrev RootTag:=Tag {t:Roots (R:=R) a b // t≠seam a b}
def indexed:RootTag (R:=R) a b→Tag {p:Hit (curves l r a b) // p≠touch h a b (seam a b)}
  | .circle i=>.circle i
  | .connector t=>.connector ⟨touch h a b t.val,fun e=>t.property (touch_inj h a b e)⟩
noncomputable def readIndex:Tag {p:Hit (curves l r a b) // p≠touch h a b (seam a b)}→RootTag (R:=R) a b
  | .circle i=>.circle i
  | .connector p=>.connector ⟨cutPhase h a b p.val,fun e=>p.property ((phase_read h a b _).symm.trans (congrArg _ e))⟩
theorem ordered_indices (j:RootTag (R:=R) a b):readIndex h a b (indexed h a b j)=j:=by
  cases j with
  | circle i=>rfl
  | connector t=>exact congrArg Tag.connector (Subtype.ext (point_read h a b t.val))
theorem no_omissions (j:Tag {p:Hit (curves l r a b) // p≠touch h a b (seam a b)}):
    indexed h a b (readIndex h a b j)=j:=by
  cases j with
  | circle i=>rfl
  | connector p=>exact congrArg Tag.connector (Subtype.ext (phase_read h a b p.val))
def measureBasis (A:Fields (G:=G) (S (curves l r a b))) (t:RootTag (R:=R) a b):G:=
  basic (curves l r a b) (touch h a b (seam a b)) A (indexed h a b t)
theorem full_spatial_basis (A B:Fields (G:=G) (S (curves l r a b))):
    Spatial (S (curves l r a b)) A B ↔ ∃k:G,∀t,measureBasis h a b B t=k*measureBasis h a b A t*k⁻¹:=by
  rw [basis_complete (curves l r a b) (touch h a b (seam a b))]
  constructor
  · rintro ⟨k,e⟩;exact ⟨k,fun t=>e (indexed h a b t)⟩
  · rintro ⟨k,e⟩;refine ⟨k,fun j=>?_⟩;have eq:=e (readIndex h a b j)
    simpa only [measureBasis,no_omissions] using eq
theorem free_spatial_basis (F:RootTag (R:=R) a b→G):
    ∃A:Fields (G:=G) (S (curves l r a b)),measureBasis h a b A=F:=by
  obtain ⟨A,all⟩:=free_basis (curves l r a b) (touch h a b (seam a b)) (F ∘ readIndex h a b)
  exact ⟨A,funext fun j=>by dsimp only [measureBasis];rw [all];exact congrArg F (ordered_indices h a b j)⟩
#print axioms all_touches
#print axioms full_spatial_basis
#print axioms free_spatial_basis
end LQG.Kinematics.Trefoil.TorusKnot.Intersection
