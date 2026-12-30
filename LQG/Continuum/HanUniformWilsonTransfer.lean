import LQG.Continuum.HanPolarWilsonPatch
import LQG.Continuum.HanPhysicalBoxTaggedBoost
/-! Actual polar links: a uniformly chosen plaquette's compressed
Lorentzian spin-n normalized trace tends to its bare SU(2) Wilson trace
in probability for every fixed n, even on physically growing boxes. -/
noncomputable section
open Set Finset Filter MeasureTheory
open scoped ENNReal Topology
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket BoostRadial PolarHaar CenterResidue LQG.Kinematics.Graph
variable {V:Type*}[Fintype V][AddCommGroup V]
def extract (δ:Axis→V)(v:V)(d:Plane)(Y:Both V):LocalPolar:=
 (fun k=>Y.1 (v+siteStep δ d k), fun k=>brot δ v d k Y.2)
def wilson (n:ℕ)(U:SU2):ℝ:=(Spin.character n U/((n:ℂ)+1)).re
theorem measured_read (δ:Axis→V)(v:V)(d:Plane)(g:ℝ)(n:ℕ)(Y:Both V):
 polarRead g n d (extract δ v d Y)=(readSpin δ v d n g (fieldOf Y.1) Y.2).re:=rfl
theorem measured_link (δ:Axis→V)(v:V)(d:Plane)(n:ℕ)(Y:Both V):
 compactRead n (extract δ v d Y)=wilson n (squareHol δ v d Y.2):=rfl
theorem polar_union {I:Type*}[Fintype I]{t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m)(F:I→Set (Both V)):
 polarProb δ t g m (⋃i,F i) ≤ ∑i,polarProb δ t g m (F i):=by
  classical
  let μ:=originalMeasure V
  let w:=fun Y=>‖model δ (3*m+1) (t^3/4) g Y‖ₑ
  have fin:∀i∈(univ:Finset I),(∫⁻Y in F i,w Y ∂μ)≠⊤:=fun i _=>
    ((lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)).trans_lt
      (source_mass_finite δ (by omega:3 ≤ 3*m+1) (band_switch ht).1 g)).ne
  have a:(∫⁻Y in ⋃i,F i,w Y ∂μ) ≤ ∑i,∫⁻Y in F i,w Y ∂μ:=by simpa only [tsum_fintype] using lintegral_iUnion_le (μ:=μ) F w
  have b:=ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fin) a
  rw [ENNReal.toReal_sum fin] at b;unfold polarProb;rw [←Finset.sum_div];exact div_le_div_of_nonneg_right b ENNReal.toReal_nonneg
def readError (δ:Axis→V)(g:ℝ)(n:ℕ)(v:V)(d:Plane)(e:ℝ):Set (Both V):=
 {Y|e ≤ |(readSpin δ v d n g (fieldOf Y.1) Y.2).re-wilson n (squareHol δ v d Y.2)|}
theorem uniform_trace_transfer {t:ℝ}(ht:t∈band)(g:ℝ)(n:ℕ){e ε:ℝ}(ep:0<e)(εp:0<ε):
 ∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V)(v:V)(d:Plane),
 polarProb δ t g m (readError δ g n v d e)<ε:=by
  have plane(d:Plane):∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V)(v:V),
   polarProb δ t g m (readError δ g n v d e)<ε:=by
    obtain ⟨b,bp,H⟩:=patch_read_gap g n d ep
    filter_upwards [physical_tagged_boost.{u} ht g bp (show 0<ε/29 by positivity),eventually_ge_atTop (1:ℕ)] with m hh hm
    intro V _ _ δ v
    let F(p:Fin 4×Fin 7):=bareAway (v+siteStep δ d p.1) p.2 b
    have sub:readError δ g n v d e ⊆ ⋃p,F p:=by
      intro Y h;obtain ⟨p,away⟩:=H (extract δ v d Y) h;exact Set.mem_iUnion.mpr ⟨p,away⟩
    have main:polarProb δ t g m (readError δ g n v d e) ≤ ∑p:Fin 4×Fin 7,ε/29:=
     ((polar_subset ht δ g hm sub).trans (polar_union ht δ g hm F)).trans (Finset.sum_le_sum (fun p _=>(hh V δ _ _).le))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at main
    norm_num at main;linarith
  filter_upwards [Filter.eventually_all.mpr plane] with m hm;intro V _ _ δ v d;exact hm d V δ v
#print axioms polar_union
#print axioms uniform_trace_transfer
end LQG.Continuum.HanBulk
