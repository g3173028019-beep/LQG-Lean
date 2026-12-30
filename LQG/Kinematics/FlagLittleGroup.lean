import LQG.Kinematics.FlagSpinDiffeomorphism
import LQG.Kinematics.DigonDiffClasses
/-! A true finite graph stabilizer acts on its magnetic decoration by a
finite permutation orbit, even when the ambient stabilizer is infinite.
The orbit size is intrinsic to the full spatial equivalence class. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.FlagPW
open PL Set
open Symmetry (G)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Class:=Quotient (MulAction.orbitRel G Mode)
def cls (m:Mode):Class:=Quotient.mk _ m
theorem same (m n:Mode):cls m=cls n ↔ ∃F:G,F•n=m:=by
  constructor
  · intro e;exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact e))
  · intro e;exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr e))
theorem cls_move (F:G) (m:Mode):cls (F•m)=cls m:=(same ..).mpr ⟨F,rfl⟩
def stamp (m:Mode):Digon.Foot:=⟨m.support⟩
theorem stamp_inj {m n:Mode}:stamp m=stamp n ↔ m.support=n.support:=by
  constructor
  · intro h;exact Finset.coe_injective (congrArg Digon.Foot.s h)
  · intro h;apply Digon.Foot.ext;exact congrArg ((↑):Finset Inc→Set Inc) h
theorem stamp_move (F:G) (m:Mode):stamp (F•m)=F•stamp m:=by
  apply Digon.Foot.ext;change ((m.support.map (Symmetry.flagEquiv F).toEmbedding : Finset Inc):Set Inc)=Symmetry.incident F '' (m.support:Set Inc)
  exact Finset.coe_map _ _
abbrev Local (m:Mode):={n:Mode // cls n=cls m ∧ stamp n=stamp m}
def palette (m:Mode):Finset Spin.Label:=insert 0 (m.support.image m)
theorem colored (m:Mode) (i:Inc):m i∈palette m:=by
  by_cases h:i∈m.support
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,h,rfl⟩)
  · rw [Finsupp.notMem_support_iff.mp h];exact Finset.mem_insert_self ..
theorem palette_local (m:Mode) (n:Local m) (i:Inc):n.val i∈palette m:=by
  obtain ⟨F,e⟩:=(same ..).mp n.property.1;rw [←e]
  obtain ⟨j,e'⟩:=(Symmetry.flagEquiv F).surjective i;rw [←e']
  change move F m (Symmetry.incident F j)∈palette m;rw [move_at];exact colored m j
def word (m:Mode) (n:Local m) (i:m.support):palette m:=⟨n.val i.val,palette_local m n i.val⟩
theorem word_injective (m:Mode):Function.Injective (word m):=by
  intro n k eq;apply Subtype.ext;ext i
  by_cases h:i∈m.support
  · exact congrArg Subtype.val (congrFun eq ⟨i,h⟩)
  · have hn:i∉n.val.support:=by rw [stamp_inj.mp n.property.2];exact h
    have hk:i∉k.val.support:=by rw [stamp_inj.mp k.property.2];exact h
    rw [Finsupp.notMem_support_iff.mp hn,Finsupp.notMem_support_iff.mp hk]
instance (m:Mode):Finite (Local m):=Finite.of_injective _ (word_injective m)
instance (m:Mode):Fintype (Local m):=Fintype.ofFinite _
instance (m:Mode):Nonempty (Local m):=⟨⟨m,rfl,rfl⟩⟩
def relocate (F:G) (m:Mode):Local m≃Local (F•m) where
  toFun n:=⟨F•n.val,by rw [cls_move,cls_move];exact n.property.1,by rw [stamp_move,stamp_move,n.property.2]⟩
  invFun n:=⟨F⁻¹•n.val,by rw [cls_move,n.property.1,cls_move],by rw [stamp_move,n.property.2,stamp_move,inv_smul_smul]⟩
  left_inv n:=Subtype.ext (inv_smul_smul F n.val)
  right_inv n:=Subtype.ext (smul_inv_smul F n.val)
def mult (m:Mode):ℕ:=Fintype.card (Local m)
theorem mult_positive (m:Mode):0 < mult m:=Fintype.card_pos
theorem mult_class {m n:Mode} (eq:cls m=cls n):mult m=mult n:=by
  obtain ⟨F,rfl⟩:=(same ..).mp eq;exact (Fintype.card_congr (relocate F n)).symm
#print axioms word_injective
#print axioms mult_class
end LQG.Kinematics.Graph.Curved.Atlas.FlagPW

