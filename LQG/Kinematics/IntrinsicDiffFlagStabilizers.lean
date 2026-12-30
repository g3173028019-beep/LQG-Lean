import LQG.Kinematics.IndexFourierPermutations
import LQG.Kinematics.IntrinsicGaussSpinCompleteness
/-! Finite residual symmetries for the *entire global analytic Diff(ℝ³)*
action on physical carrier-point incidences. A stabilizer need not itself be
finite: its effect on a finite magnetic decoration factors through the
permutations of the actual marked flag set. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Orbits
open PL Set MeasureTheory Spin
open scoped Pointwise InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Mode:=IndexFourier.Mode Flag
instance flagAction:MulAction Diff Flag where
  smul F i:=i.move F
  one_smul i:=i.move_one
  mul_smul F K i:=(i.move_mul F K).symm
def perm (F:Diff):Flag≃Flag:=MulAction.toPerm F
instance modeAction:MulAction Diff Mode where
  smul F m:=IndexFourier.move (perm F) m
  one_smul m:=by ext i;change IndexFourier.move (perm 1) m i=m i;rw [←i.move_one,show i.move 1=perm 1 i from rfl,IndexFourier.move_at];exact congrArg m i.move_one.symm
  mul_smul F K m:=by
    ext i;obtain ⟨b,rfl⟩:=(perm (F*K)).surjective i
    change IndexFourier.move (perm (F*K)) m (perm (F*K) b)=IndexFourier.move (perm F) (IndexFourier.move (perm K) m) (perm (F*K) b)
    rw [IndexFourier.move_at,show (perm (F*K)) b=perm F (perm K b) from (b.move_mul F K).symm,IndexFourier.move_at,IndexFourier.move_at]
def bankU (F:Diff):Bipartite.BankH→ₗᵢ[ℂ]Bipartite.BankH:=IndexFourier.U (perm F)
theorem moved (F:Diff) (m:Mode):bankU F (IndexFourier.basis m)=IndexFourier.basis (F•m):=IndexFourier.permutation _ _
def cls (m:Mode):Quotient (MulAction.orbitRel Diff Mode):=Quotient.mk _ m
abbrev Class:=Quotient (MulAction.orbitRel Diff Mode)
theorem same (m n:Mode):cls m=cls n ↔ ∃F:Diff,F•n=m:=by
  constructor;exact fun e=>MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact e))
  exact fun e=>Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr e))
theorem cls_move (F:Diff) (m:Mode):cls (F•m)=cls m:=(same ..).mpr ⟨F,rfl⟩
def footprint (m:Mode):Set Flag:=m.support
theorem footprint_move (F:Diff) (m:Mode):footprint (F•m)=F•footprint m:=by
  change ((m.support.map (perm F).toEmbedding:Finset Flag):Set Flag)=_
  rw [Finset.coe_map];rfl
abbrev Local (m:Mode):={n:Mode // cls n=cls m ∧ footprint n=footprint m}
def palette (m:Mode):Finset Label:=insert 0 (m.support.image m)
theorem possible (m:Mode) (i:Flag):m i∈palette m:=by
  by_cases h:i∈m.support
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,h,rfl⟩)
  · rw [Finsupp.notMem_support_iff.mp h];exact Finset.mem_insert_self ..
def code (m:Mode) (n:Local m) (i:m.support):palette m:=⟨n.val i.val,by
  obtain ⟨F,e⟩:=(same ..).mp n.property.1;rw [←e];obtain ⟨j,h⟩:=(perm F).surjective i.val
  change IndexFourier.move (perm F) m i.val∈palette m;rw [←h,IndexFourier.move_at];exact possible m j⟩
theorem code_injective (m:Mode):Function.Injective (code m):=by
  intro n k eq;apply Subtype.ext;ext i;by_cases h:i∈m.support
  · exact congrArg Subtype.val (congrFun eq ⟨i,h⟩)
  · have hn:i∉n.val.support:=fun t=>h (show i∈footprint m from n.property.2 ▸ (show i∈footprint n.val from t))
    have hk:i∉k.val.support:=fun t=>h (show i∈footprint m from k.property.2 ▸ (show i∈footprint k.val from t))
    rw [Finsupp.notMem_support_iff.mp hn,Finsupp.notMem_support_iff.mp hk]
instance (m:Mode):Finite (Local m):=Finite.of_injective _ (code_injective m)
instance (m:Mode):Fintype (Local m):=Fintype.ofFinite _
instance (m:Mode):Nonempty (Local m):=⟨⟨m,rfl,rfl⟩⟩
def mult (m:Mode):ℕ:=Fintype.card (Local m)
theorem mult_pos (m:Mode):0 < mult m:=Fintype.card_pos
theorem same_mult {m n:Mode} (h:cls m=cls n):mult m=mult n:=by
  obtain ⟨F,rfl⟩:=(same _ _).mp h
  let e:Local n≃Local (F•n):={
    toFun:=fun v=>⟨F•v.val,by rw [cls_move,cls_move];exact v.property.1,by rw [footprint_move,footprint_move,v.property.2]⟩
    invFun:=fun v=>⟨F⁻¹•v.val,by rw [cls_move,v.property.1,cls_move],by rw [footprint_move,v.property.2,footprint_move,inv_smul_smul]⟩
    left_inv:=fun v=>Subtype.ext (inv_smul_smul F v.val)
    right_inv:=fun v=>Subtype.ext (smul_inv_smul F v.val)}
  exact (Fintype.card_congr e).symm
#print axioms moved
#print axioms code_injective
#print axioms same_mult
end LQG.Kinematics.Graph.AnalyticLines.Orbits
