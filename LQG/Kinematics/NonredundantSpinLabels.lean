import LQG.Kinematics.PinnedSpinFourier
/-! A global color is a genuinely finitely supported function of the
spatially embedded pinned edges. A spin-zero label is identically vacuum;
retaining or deleting any zero-colored sites creates no new state. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Pin
open PL MeasureTheory Spin
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Color:=Flag→₀ℕ
abbrev Decoration:=Flag→₀Label
def levels (n:Color) (i:n.support):ℕ:=n i.val
abbrev Mag (n:Color):=Spin.Indices (levels n)
def spread (J:Finset Flag) (s:J→Label):Decoration:=Finsupp.embDomain (⟨Subtype.val,Subtype.val_injective⟩:J↪Flag) (Finsupp.equivFunOnFinite.symm s)
theorem spread_at (J:Finset Flag) (s:J→Label) (i:J):spread J s i.val=s i:=Finsupp.embDomain_apply_self (⟨Subtype.val,Subtype.val_injective⟩:J↪Flag) (Finsupp.equivFunOnFinite.symm s) i
theorem spread_out (J:Finset Flag) (s:J→Label) {i:Flag} (h:i∉J):spread J s i=0:=Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨v,rfl⟩;exact h v.property)
def colored (n:Color) (p:Mag n):Decoration:=spread n.support (Spin.Block.labels (levels n) p)
theorem color_read (n:Color) (p:Mag n) (i:Flag):(colored n p i).twiceJ=n i:=by
  by_cases h:i∈n.support
  · exact congrArg Label.twiceJ (spread_at _ (Spin.Block.labels (levels n) p) ⟨i,h⟩)
  · rw [colored,spread_out _ _ h,Finsupp.notMem_support_iff.mp h];rfl
theorem spinzero (l:Label) (h:l.twiceJ=0):l=0:=by
  rcases l with ⟨j,a,b⟩;change j=0 at h;subst j
  have u (i:Spin.I 0):i=0:=by apply Fin.ext;have hi:=i.isLt;change i.val<1 at hi;change i.val=0;omega
  have x:=u a;have y:=u b;subst a;subst b;rfl
def colorOf (m:Decoration):Color:=m.mapRange Label.twiceJ rfl
def magneticOf (m:Decoration):Mag (colorOf m):=fun i=>((m i.val).src,(m i.val).tgt)
theorem unique_labels (m:Decoration):colored (colorOf m) (magneticOf m)=m:=by
  ext i;by_cases h:i∈(colorOf m).support
  · exact spread_at _ _ ⟨i,h⟩
  · rw [colored,spread_out _ _ h];exact (spinzero _ (Finsupp.notMem_support_iff.mp h)).symm
def globalTag (m:Decoration):FlagPW.Mode:=Finsupp.embDomain inc m
theorem globalTag_injective:Function.Injective globalTag:=Finsupp.embDomain_injective inc
theorem tag_spread (J:Finset Flag) (s:J→Label):tag (address J) s=globalTag (spread J s):=by
  ext i
  by_cases z:i∈Set.range inc
  · obtain ⟨p,rfl⟩:=z;rw [globalTag,Finsupp.embDomain_apply_self]
    by_cases h:p∈J
    · exact (tag_at (address J) s ⟨p,h⟩).trans (spread_at J s ⟨p,h⟩).symm
    · rw [spread_out _ _ h,tag_missing];rintro ⟨q,e⟩;exact h (inc.injective e ▸ q.property)
  · rw [globalTag,Finsupp.embDomain_of_notMem_range _ _ _ z,tag_missing];rintro ⟨p,rfl⟩;exact z ⟨p.val,rfl⟩
def bare (n:Color) (p:Mag n):Hilbert:=cylinder n.support (Block.mode (levels n) p)
theorem bare_tag (n:Color) (p:Mag n):compare (bare n p)=FlagPW.basis (globalTag (colored n p)):=by
  rw [bare,Block.mode,coordinate,tag_spread];rfl
theorem minimal_chart (J:Finset Flag) (s:J→Label):cylinder J (PW.state J s)=bare (colorOf (spread J s)) (magneticOf (spread J s)):=by
  apply compare.injective;rw [coordinate,tag_spread,bare_tag,unique_labels]
theorem different {n m:Color} (h:n≠m) (p:Mag n) (q:Mag m):inner ℂ (bare n p) (bare m q)=0:=by
  rw [←compare.inner_map_map,bare_tag,bare_tag,orthonormal_iff_ite.mp FlagPW.orthonormal]
  apply ite_eq_right;intro eq;apply h;ext i
  exact (color_read n p i).symm.trans ((congrArg (fun z:Decoration=>(z i).twiceJ) (globalTag_injective eq)).trans (color_read m q i))
#print axioms unique_labels
#print axioms minimal_chart
#print axioms different
end LQG.Kinematics.Graph.Curved.Atlas.Pin

