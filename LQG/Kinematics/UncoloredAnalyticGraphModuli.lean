import LQG.Kinematics.IntrinsicFiveTangentPetals
/-! Forgetting all labels does not eliminate the continuous modulus. A
fixed finite marked flag bank can accommodate only finitely many members
of the one-real-parameter family, even allowing arbitrary real-analytic
spatial diffeomorphisms. This will not count catalogue labels as physics. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents
open PL Set
open scoped Pointwise
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def Fits (s:ℝ) (J:Finset Flag):Prop:=∃F:Diff,∀i:Fin 5,(flagAt s i 0).move F∈J
theorem finitely_fit (J:Finset Flag):Set.Finite {s:ℝ|Fits s J}:=by
  let B:={s:ℝ//Fits s J};let reach (s:B):Diff:=s.property.choose
  let code (s:B) (i:Fin 5):J:=⟨(flagAt s.val i 0).move (reach s),s.property.choose_spec i⟩
  have inj:Function.Injective code:=by
    intro a b e;apply Subtype.ext
    apply immutable ((reach b)⁻¹*reach a) (fun _=>0) (fun _=>0)
    intro i
    have h:(flagAt a.val i 0).move (reach a)=(flagAt b.val i 0).move (reach b):=congrArg Subtype.val (congrFun e i)
    have q:=congrArg (Flag.move (reach b)⁻¹) h
    simpa only [Flag.move_mul,inv_mul_cancel,Flag.move_one] using q
  haveI:Finite B:=Finite.of_injective code inj
  exact Set.toFinite _
abbrev PetalIndex:=Fin 5×Bool×Bool
def petalFlag (s:ℝ) (k:PetalIndex):Flag:=if k.2.2 then flagEnd s k.1 (if k.2.1 then 1 else 0) else flagAt s k.1 (if k.2.1 then 1 else 0)
def inventory (s:ℝ):Finset Flag:=Finset.univ.image (petalFlag s)
theorem marked_in (s:ℝ) (i:Fin 5):flagAt s i 0∈inventory s:=Finset.mem_image.mpr ⟨(i,false,false),Finset.mem_univ _,rfl⟩
abbrev Shape:=Quotient (MulAction.orbitRel Diff (Set Flag))
def shape (s:ℝ):Shape:=Quotient.mk _ (inventory s:Set Flag)
theorem fits_of_equal {s t:ℝ} (e:shape t=shape s):Fits s (inventory t):=by
  have h:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact e))
  obtain ⟨F,hF⟩:=h
  refine ⟨F,fun i=>?_⟩
  have m:(F•(flagAt s i 0))∈F•(inventory s:Set Flag):=Set.smul_mem_smul_set (marked_in s i)
  rw [hF] at m;exact m
theorem uncountably_many:¬(Set.range shape).Countable:=by
  intro c;letI:Countable (Set.range shape):=c.to_subtype
  let f (s:ℝ):Set.range shape:=⟨shape s,mem_range_self s⟩
  have I:Countable ℝ:=Set.Countable.of_preimage_singleton (f:=f) (by
    rintro ⟨_,⟨t,rfl⟩⟩;apply (finitely_fit (inventory t)).countable.mono
    intro s hs;apply fits_of_equal
    exact (congrArg Subtype.val (show f s=⟨shape t,mem_range_self t⟩ from hs)).symm)
  exact not_countable I
#print axioms finitely_fit
#print axioms uncountably_many
end LQG.Kinematics.Graph.AnalyticLines.Tangents
