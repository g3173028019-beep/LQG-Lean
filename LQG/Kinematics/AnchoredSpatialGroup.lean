import LQG.Kinematics.AnchoredArcIdentity
import Mathlib.Analysis.Calculus.ContDiff.Basic
/-! The entire subgroup of ambient C¹ diffeomorphisms that sends
oriented anchored atlas arcs to oriented anchored atlas arcs, in both
directions. The action on path labels follows from unparametrized
geometry; no chosen parametrization, lift, or isometry is part of a member. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL Set
set_option backward.isDefEq.respectTransparency false
structure Image (F:Point→Point) (i j:Pin.Flag):Prop where
  src:Pin.src j=F (Pin.src i)
  dst:Pin.dst j=F (Pin.dst i)
  trace:arc j=F '' arc i
theorem image_unique {F:Point→Point} {i j k:Pin.Flag} (h:Image F i j) (g:Image F i k):j=k:=
  arc_ext (h.src.trans g.src.symm) (h.dst.trans g.dst.symm) (h.trace.trans g.trace.symm)
theorem image_id (i:Pin.Flag):Image id i i:=⟨rfl,rfl,(Set.image_id _).symm⟩
theorem chain {F K:Point→Point} {i j k:Pin.Flag} (a:Image F j k) (b:Image K i j):Image (F ∘ K) i k:=
  ⟨a.src.trans (congrArg F b.src),a.dst.trans (congrArg F b.dst),by rw [a.trace,b.trace,image_image];rfl⟩
def Good (F:Point→Point):Prop:=ContDiff ℝ 1 F ∧ ∀i:Pin.Flag,∃j,Image F i j
theorem good_id:Good id:=⟨contDiff_id,fun i=>⟨i,image_id i⟩⟩
theorem good_comp {F K:Point→Point} (a:Good F) (b:Good K):Good (F ∘ K):=by
  refine ⟨a.1.comp b.1,?_⟩;intro i;obtain ⟨j,jh⟩:=b.2 i;obtain ⟨k,kh⟩:=a.2 j;exact ⟨k,chain kh jh⟩
def group:Subgroup (Point≃ₜPoint) where
  carrier:={F|Good F ∧ Good F.symm}
  one_mem':=⟨good_id,good_id⟩
  mul_mem' {f g} a b:=⟨good_comp (F:=⇑f) (K:=⇑g) a.1 b.1,good_comp (F:=⇑g.symm) (K:=⇑f.symm) b.2 a.2⟩
  inv_mem' {f} h:=⟨h.2,h.1⟩
abbrev G:=↥group
def dest (F:G) (i:Pin.Flag):Pin.Flag:=Classical.choose (F.property.1.2 i)
theorem image_dest (F:G) (i:Pin.Flag):Image F.val i (dest F i):=Classical.choose_spec (F.property.1.2 i)
theorem dest_one (i:Pin.Flag):dest 1 i=i:=image_unique (image_dest 1 i) (image_id i)
theorem dest_mul (F K:G) (i:Pin.Flag):dest F (dest K i)=dest (F*K) i:=image_unique (chain (image_dest F _) (image_dest K i)) (image_dest (F*K) i)
def perm (F:G):Pin.Flag≃Pin.Flag where
  toFun:=dest F
  invFun:=dest F⁻¹
  left_inv i:=by rw [dest_mul,inv_mul_cancel,dest_one]
  right_inv i:=by rw [dest_mul,mul_inv_cancel,dest_one]
#print axioms image_dest
#print axioms dest_mul
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
