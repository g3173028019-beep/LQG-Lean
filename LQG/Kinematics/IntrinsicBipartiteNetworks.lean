import LQG.Kinematics.AnalyticDiffGaussUnitaries
import LQG.Kinematics.GaussSpinBlocks
/-! Physical spin networks with no redundant carrier frame. Finite bipartite
graphs have carrier nodes on one side and genuine spatial vertices on the
other. Gauge at a carrier is exactly the arbitrary choice of its left frame;
at a physical vertex it is the usual Gauss right action. The combined finite
Haar projection descends to an actual Gauss-invariant holonomy L² vector. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Bipartite
open PL Set MeasureTheory MeasureTheory.Measure Spin
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
abbrev Node:=Carrier⊕Point
def source (i:Flag):Node:=.inl i.c
def target (i:Flag):Node:=.inr i.x
def sites (J:Finset Flag):Finset Node:=J.image source ∪ J.image target
def Γ (J:Finset Flag):Graph (sites J) J where
  source i:=⟨_,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,i.property,rfl⟩)⟩
  target i:=⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,i.property,rfl⟩)⟩
def anchor (c:Carrier):Flag:=⟨c,(chart c).path 0,path_in _ _⟩
def based (i:Flag):Arc:=⟨i.c,(anchor i.c).x,i.x,(anchor i.c).lies,i.lies⟩
def fix (A:Connection) (i:Flag):SU2:=A (based i)
def limit (J:Finset Flag) (w:Bank) (i:J):SU2:=w i.val
theorem actual (J:Finset Flag):MeasurePreserving (limit J) framesLaw (graphHaar J):=Interval.distinct_frames ⟨_,Subtype.val_injective⟩
def frame (J:Finset Flag) (w:Bank) (v:sites J):SU2:=Sum.elim (fun c=>(w (anchor c))⁻¹) (fun _=>1) v.val
theorem remove (J:Finset Flag) (w:Bank):limit J (fix (observe w))=(Γ J).gauge (frame J w) (limit J w):=by
  funext i;change (w (anchor i.val.c))⁻¹*w i.val=(w (anchor i.val.c))⁻¹*w i.val*(1:SU2)⁻¹;simp
def endpointRotation (J:Finset Flag) (g:Point→SU2) (v:sites J):SU2:=Sum.elim (fun c=>g (anchor c).x) g v.val
theorem local_gauge (J:Finset Flag) (g:Point→SU2) (A:Connection):
    limit J (fix (gauge g A))=(Γ J).gauge (endpointRotation J g) (limit J (fix A)):=rfl
def pre (J:Finset Flag) (f:C(J→SU2,ℂ)) (A:Connection):ℂ:=f (limit J (fix A))
theorem bounded (J:Finset Flag) (f:C(J→SU2,ℂ)):MemLp (pre J f) 2 law:=by
  apply MemLp.of_bound (f.continuous.measurable.comp (measurable_pi_iff.mpr (fun i=>measurable_pi_apply _))).aestronglyMeasurable ‖f‖
  exact Filter.Eventually.of_forall (fun A=>f.norm_coe_le_norm _)
def vector (J:Finset Flag) (f:C(J→SU2,ℂ)):Hilbert:=(bounded J f).toLp _
theorem raw (J:Finset Flag) (f:C(J→SU2,ℂ)):⇑(vector J f)=ᵐ[law] pre J f:=(bounded J f).coeFn_toLp
theorem invariant (J:Finset Flag) (f:C(J→SU2,ℂ)) (inv:(Γ J).GaugeInvariant f):vector J f∈gauss:=by
  intro g;apply Lp.ext;filter_upwards [Lp.coeFn_compMeasurePreserving (vector J f) (gauge_law g),
    (gauge_law g).quasiMeasurePreserving.ae_eq_comp (raw J f),raw J f] with A h l r
  refine h.trans (l.trans (Eq.trans ?_ r.symm));change f (limit J (fix (gauge g A)))=f (limit J (fix A));rw [local_gauge];exact inv _ _
abbrev BankH:=Lp ℂ 2 framesLaw
def view:Hilbert→ₗᵢ[ℂ]BankH:=Lp.compMeasurePreservingₗᵢ ℂ _ observed
def finite (J:Finset Flag):Space J→ₗᵢ[ℂ]BankH:=Lp.compMeasurePreservingₗᵢ ℂ _ (actual J)
theorem seen (J:Finset Flag) (f:C(J→SU2,ℂ)) (inv:(Γ J).GaugeInvariant f):
    view (vector J f)=finite J (embed f):=by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (vector J f) observed,observed.quasiMeasurePreserving.ae_eq_comp (raw J f),
    Lp.coeFn_compMeasurePreserving (embed f) (actual J),(actual J).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar J) f)] with w h l r e
  refine h.trans (l.trans (Eq.trans ?_ (r.trans e).symm));change f (limit J (fix (observe w)))=f (limit J w)
  rw [remove];exact inv _ _
def projected (J:Finset Flag) (n:J→ℕ) (p:Spin.Indices n):gauss:=
  let f:=(Γ J).gaussMean (Spin.net n p);⟨vector J f,invariant J f ((Γ J).gaussMean_invariant _)⟩
theorem physical_norm (J:Finset Flag) (f:C(J→SU2,ℂ)) (inv:(Γ J).GaugeInvariant f):‖vector J f‖=‖embed f‖:=by
  rw [←view.norm_map,seen J f inv,(finite J).norm_map]
#print axioms seen
#print axioms projected
#print axioms physical_norm
end LQG.Kinematics.Graph.AnalyticLines.Bipartite
