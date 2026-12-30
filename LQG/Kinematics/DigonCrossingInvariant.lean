import LQG.Kinematics.DigonPhysicalHilbert
import Mathlib.Data.Set.Card
/-! A computable invariant of the spatially averaged state: the number
of common points of its two actual closed arcs, not of arbitrary
extensions beyond their marked endpoints. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Digon
open PL Set
open Symmetry (G)
set_option backward.isDefEq.respectTransparency false
def subarc (c:Track) (p q:Point):Set Point:=point c '' Set.uIcc (coord c p) (coord c q)
theorem reversed (c:Track) (p q:Point):subarc c p q=subarc c q p:=by unfold subarc;rw [Set.uIcc_comm]
def edgeSet (L:Lens) (j:Fin 2):Set Point:=subarc (L.c j) (L.v 0) (L.v 1)
def crossings (L:Lens):Set Point:=edgeSet L 0∩edgeSet L 1
theorem pushed_edge (F:G) (L:Lens) (i:Fin 2):edgeSet (push F L) i=F.val '' edgeSet L i:=by
  have eq (j:Fin 2):coord ((push F L).c i) ((push F L).v j)=Symmetry.param F (L.c i) (coord (L.c i) (L.v j)):=congrArg Prod.snd (mark_push F L (i,j))
  unfold edgeSet subarc;rw [eq,eq,←Symmetry.subarc,Set.image_image,Set.image_image]
  apply congrArg (fun f:ℝ→Point=>f '' _);exact funext (Symmetry.actual F (L.c i))
theorem pushed_cross (F:G) (L:Lens):crossings (push F L)=F.val '' crossings L:=by
  simp only [crossings,pushed_edge,Set.image_inter F.val.injective]
theorem orientation_free (L K:Lens) (e:foot L=foot K):crossings L=crossings K:=by
  have p:shape L=shape K:=congrArg Foot.s e
  have c:=reordered (a:=⇑L.c) (b:=⇑K.c) (by rw [←track_image L,←track_image K,p])
  have v:=reordered (a:=⇑L.v) (b:=⇑K.v) (by rw [←vertex_image L,←vertex_image K,p])
  rcases c with ⟨c0,c1⟩|⟨c0,c1⟩ <;> rcases v with ⟨v0,v1⟩|⟨v0,v1⟩ <;> simp only [crossings,edgeSet,c0,c1,v0,v1]
  · rw [reversed (K.c 0) (K.v 1) (K.v 0),reversed (K.c 1) (K.v 1) (K.v 0)]
  · exact Set.inter_comm _ _
  · rw [reversed (K.c 0) (K.v 1) (K.v 0),reversed (K.c 1) (K.v 1) (K.v 0)];exact Set.inter_comm _ _
theorem topological_obstruction (L K:Lens) (eq:kind L=kind K):(crossings L).ncard=(crossings K).ncard:=by
  obtain ⟨F,h⟩:=(same_kind L K).mp eq
  rw [←orientation_free _ _ h,pushed_cross,Set.ncard_image_of_injective _ F.val.injective]
#print axioms pushed_cross
#print axioms topological_obstruction
end LQG.Kinematics.Graph.Curved.Atlas.Digon

