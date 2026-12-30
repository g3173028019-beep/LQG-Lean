import LQG.Kinematics.SeamFreeOrFixed
import LQG.Kinematics.PinnedModeDetection
/-! The localized geometric flow carries all magnetic cylindrical
waves into their actual shifted spin sector, not merely an abstract
permutation with matched cardinality. Moving colors are orthogonal. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Seam
open PL MeasureTheory Spin
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def relocate (a:ℝ) (m:Pin.Decoration):Pin.Decoration:=Finsupp.embDomain (perm a).toEmbedding m
theorem relocate_at (a:ℝ) (m:Pin.Decoration) (i:Pin.Flag):relocate a m (shift a i)=m i:=Finsupp.embDomain_apply_self _ m i
def addr (a:ℝ) (J:Finset Pin.Flag):J↪Inc:=(⟨Subtype.val,Subtype.val_injective⟩:J↪Pin.Flag).trans ((perm a).toEmbedding.trans Pin.inc)
private theorem pull_ext {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ:Measure X} {ν:Measure Y} {f g:X→Y}
    (p:MeasurePreserving f μ ν) (q:MeasurePreserving g μ ν) (v:Lp ℂ 2 ν) (h:f=g):Lp.compMeasurePreserving _ p v=Lp.compMeasurePreserving _ q v:=by subst g;rfl
theorem observed_placement (a:ℝ) (J:Finset Pin.Flag) (v:Space J):
    Pin.compare (U a (Pin.cylinder J v))=Pin.read (addr a J) v:=by
  change Lp.compMeasurePreserving _ Pin.raw_law (Pin.view (U a (Pin.cylinder J v)))=_
  rw [pin_action,Pin.view_chart]
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v))=Lp.compMeasurePreserving _ _ v
  simp only [←Lp.compMeasurePreserving_comp_apply];apply pull_ext;rfl
theorem tag_relocate (a:ℝ) (J:Finset Pin.Flag) (s:J→Label):Pin.tag (addr a J) s=Pin.globalTag (relocate a (Pin.spread J s)):=by
  ext i
  by_cases z:i∈Set.range Pin.inc
  · obtain ⟨p,rfl⟩:=z;rw [Pin.globalTag,Finsupp.embDomain_apply_self]
    obtain ⟨j,e⟩:=(perm a).surjective p;change shift a j=p at e;rw [←e,relocate_at]
    by_cases h:j∈J
    · exact (Pin.tag_at (addr a J) s ⟨j,h⟩).trans (Pin.spread_at J s ⟨j,h⟩).symm
    · rw [Pin.spread_out _ _ h,Pin.tag_missing];rintro ⟨q,e⟩;exact h ((perm a).injective (Pin.inc.injective e) ▸ q.property)
  · rw [Pin.globalTag,Finsupp.embDomain_of_notMem_range _ _ _ z,Pin.tag_missing];rintro ⟨q,rfl⟩;exact z ⟨shift a q.val,rfl⟩
theorem actual_state (a:ℝ) (n:Pin.Color) (p:Pin.Mag n):U a (Pin.bare n p)=Pin.bare (Pin.colorOf (relocate a (Pin.colored n p))) (Pin.magneticOf (relocate a (Pin.colored n p))):=by
  apply Pin.compare.injective;rw [Pin.bare_tag,Pin.unique_labels,Pin.bare,Block.mode,observed_placement,Pin.raw_state,tag_relocate];rfl
theorem color_shift (a:ℝ) (n:Pin.Color) (p:Pin.Mag n):Pin.colorOf (relocate a (Pin.colored n p))=slide a n:=by
  ext i;obtain ⟨j,e⟩:=(perm a).surjective i;change shift a j=i at e;rw [←e]
  change (relocate a (Pin.colored n p) (shift a j)).twiceJ=slide a n (shift a j)
  rw [relocate_at,slide_at,Pin.color_read]
theorem static_support (n:Pin.Color) (h:¬Active n) (a:ℝ) (p:Pin.Mag n):U a (Pin.bare n p)=Pin.bare n p:=by
  apply Pin.compare.injective;rw [Pin.bare,observed_placement,Pin.compare_local]
  have e:addr a n.support=Pin.address n.support:=by
    apply Function.Embedding.ext;intro i;change Pin.inc (shift a i.val)=Pin.inc i.val;apply congrArg
    have t:Static i.val:=by by_contra m;exact h ⟨i.val,i.property,m⟩
    exact t a
  rw [e]
theorem active_slide (a:ℝ) {n:Pin.Color} (h:Active n):Active (slide a n):=by
  obtain ⟨i,hi,move⟩:=h;refine ⟨shift a i,by rw [Finsupp.mem_support_iff,slide_at];exact Finsupp.mem_support_iff.mp hi,?_⟩
  intro k;apply move;intro b;apply (perm a).injective
  change shift a (shift b i)=shift a i;rw [shift_add,add_comm,←shift_add];exact k b
theorem mobile_orth (n:Pin.Color) (p:Pin.Mag n) (h:Active n):Orthonormal ℂ (fun a:ℝ=>U a (Pin.bare n p)):=by
  rw [orthonormal_iff_ite];intro a b;by_cases e:a=b
  · subst b;rw [(U a).inner_map_map,←Pin.compare.inner_map_map,Pin.bare_tag,orthonormal_iff_ite.mp FlagPW.orthonormal];simp
  · rw [ite_eq_right e,actual_state a,actual_state b];apply Pin.different
    rw [color_shift,color_shift];exact fun eq=>e (color_free n h eq)
#print axioms actual_state
#print axioms mobile_orth
end LQG.Kinematics.Graph.Curved.Atlas.Seam
