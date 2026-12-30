import LQG.Kinematics.AnchoredGroupRepresentation
import LQG.Kinematics.PinnedModeDetection
/-! Minimal-support, normalized waves of genuine based transports are
permuted exactly by the entire anchored spatial group. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL MeasureTheory Spin
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Mode:=Pin.Decoration
def state (m:Mode):Hilbert:=Pin.bare (Pin.colorOf m) (Pin.magneticOf m)
theorem seen (m:Mode):Pin.compare (state m)=FlagPW.basis (Pin.globalTag m):=by rw [state,Pin.bare_tag,Pin.unique_labels]
theorem orth:Orthonormal ℂ state:=by
  rw [orthonormal_iff_ite];intro m n;rw [←Pin.compare.inner_map_map,seen,seen,orthonormal_iff_ite.mp FlagPW.orthonormal];simp [Pin.globalTag_injective.eq_iff]
def move (F:G) (m:Mode):Mode:=Finsupp.embDomain (perm F).toEmbedding m
theorem moved_at (F:G) (m:Mode) (i:Pin.Flag):move F m (dest F i)=m i:=Finsupp.embDomain_apply_self _ m i
instance:MulAction G Mode where
  smul:=move
  one_smul m:=by ext i;change move 1 m i=m i;rw [←dest_one i,moved_at,dest_one]
  mul_smul F K m:=by
    ext j;change move (F*K) m j=move F (move K m) j
    obtain ⟨i,e⟩:=(perm (F*K)).surjective j;change dest (F*K) i=j at e
    rw [←e,moved_at,←dest_mul,moved_at,moved_at]
def readAt (F:G) (J:Finset Pin.Flag):J↪Inc:=(⟨Subtype.val,Subtype.val_injective⟩:J↪Pin.Flag).trans ((perm F).toEmbedding.trans Pin.inc)
theorem transport_chart (F:G) (J:Finset Pin.Flag) (v:Space J):
    Pin.compare (U F (Pin.cylinder J v))=Pin.read (readAt F J) v:=by
  change Lp.compMeasurePreserving _ Pin.raw_law (Pin.view (U F (Pin.cylinder J v)))=_
  rw [natural,Pin.view_chart]
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v))=Lp.compMeasurePreserving _ _ v
  simp only [←Lp.compMeasurePreserving_comp_apply];apply eq_pull;rfl
private theorem push_comp {X Y Z V:Type*} [Zero V] (e:X↪Y) (j:Y↪Z) (v:X→₀V):
    Finsupp.embDomain (e.trans j) v=Finsupp.embDomain j (Finsupp.embDomain e v):=by
  ext z;by_cases r:z∈Set.range j
  · obtain ⟨y,rfl⟩:=r;rw [Finsupp.embDomain_apply_self]
    by_cases s:y∈Set.range e
    · obtain ⟨x,rfl⟩:=s;exact (Finsupp.embDomain_apply_self (e.trans j) v x).trans (Finsupp.embDomain_apply_self e v x).symm
    · rw [Finsupp.embDomain_of_notMem_range e _ _ s,Finsupp.embDomain_of_notMem_range];rintro ⟨x,h⟩;exact s ⟨x,j.injective h⟩
  · rw [Finsupp.embDomain_of_notMem_range j _ _ r,Finsupp.embDomain_of_notMem_range];rintro ⟨x,rfl⟩;exact r ⟨e x,rfl⟩
theorem tag_moved (F:G) (J:Finset Pin.Flag) (s:J→Label):Pin.tag (readAt F J) s=Pin.globalTag (F•Pin.spread J s):=by
  change Finsupp.embDomain _ _=Finsupp.embDomain Pin.inc (Finsupp.embDomain (perm F).toEmbedding _)
  unfold Pin.spread;rw [←push_comp,←push_comp];rfl
theorem acts (F:G) (m:Mode):U F (state m)=state (F•m):=by
  apply Pin.compare.injective;rw [seen,state,Pin.bare,Block.mode,transport_chart,Pin.raw_state,tag_moved]
  change FlagPW.basis (Pin.globalTag (F•Pin.colored (Pin.colorOf m) (Pin.magneticOf m)))=_
  rw [Pin.unique_labels]
#print axioms orth
#print axioms acts
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
