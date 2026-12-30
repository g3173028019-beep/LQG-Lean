import LQG.Kinematics.EmbeddedWilsonSeparation
/-! Under the *whole* moving-cut spatial group, any two transported
closed, simple-interior Wilson states with different physical traces
are exactly orthogonal, regardless of spin or shared subarcs. This
is an actual Gauss-Hilbert matrix coefficient, not a stipulated
orthogonality of geometric labels. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut
open PL Set Filter MeasureTheory GermDiff
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
def src (e:Piece):Point:=point e.c e.s
def dst (e:Piece):Point:=point e.c e.t
inductive Runs:List Piece→Point→Point→Prop
  | nil (p:Point):Runs [] p p
  | next (e:Piece) {w:List Piece} {q:Point} (rest:Runs w (dst e) q):Runs (e::w) (src e) q
theorem Runs.gauge {w p q} (route:Runs w p q) (z:Pin.Seed) (g:Point→SU2):
    word w (ArcDiff.localGauge g z)=g p*word w z*(g q)⁻¹:=by
  induction route with
  | nil p=>simp [word]
  | @next e w q path ih=>
    have piece:hol e (ArcDiff.localGauge g z)=g (src e)*hol e z*(g (dst e))⁻¹:=by unfold hol rel src dst;simp only [ArcDiff.gauge_value];group
    change hol e _*word w _=g _*(hol e _*word w _)*(g _)⁻¹;rw [piece,ih];group
theorem raw_value (w:List Piece) (j:ℕ):⇑(state w j)=ᵐ[Curved.law] (f w j ∘ Pin.record):=
  (Lp.coeFn_compMeasurePreserving (wave w j) Pin.record_law).trans (Pin.record_law.quasiMeasurePreserving.ae_eq_comp (val_wave w j))
theorem cycle_gauss {w p} (route:Runs w p p) (j:ℕ):state w j∈SpinChart.fixed:=by
  intro g;apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (state w j) (gauge_law g),
    (gauge_law g).quasiMeasurePreserving.ae_eq_comp (raw_value w j),raw_value w j] with z a b c
  have cov:f w j (Pin.record (graph.gauge g z))=f w j (Pin.record z):=by
    rw [ArcDiff.gauge_record];unfold f;rw [route.gauge,Spin.character_conjugate]
  exact a.trans (b.trans (cov.trans c.symm))
def loopState {w p} (route:Runs w p p) (j:ℕ):SpinChart.fixed:=⟨state w j,cycle_gauss route j⟩
theorem separated_images₁ (F K:GermDiff.spatial) (w v:List Piece) (j k:ℕ) (nz:j≠0) (hw:Separated w)
    (miss:¬ F.val '' trace w⊆K.val '' trace v):
    inner ℂ (GermDiff.U F (state w j)) (GermDiff.U K (state v k))=0:=by
  have no:¬ trace w⊆(F⁻¹*K).val '' trace v:=by
    intro inc;apply miss;rintro _ ⟨x,hx,rfl⟩;obtain ⟨y,hy,xy⟩:=inc hx
    exact ⟨y,hy,(F.val.apply_symm_apply (K.val y)).symm.trans (congrArg F.val xy)⟩
  rw [←(GermDiff.unit F⁻¹).inner_map_map]
  change inner ℂ (GermDiff.U F⁻¹ (GermDiff.U F _)) (GermDiff.U F⁻¹ (GermDiff.U K _))=0
  rw [GermDiff.U_mul,GermDiff.U_mul,inv_mul_cancel,GermDiff.U_one,transport]
  exact character_orthogonal _ _ j k nz hw (by rwa [moved_trace])
theorem distinct_traces (F K:GermDiff.spatial) {w v:List Piece} {p q:Point}
    (a:Runs w p p) (b:Runs v q q) (hw:Separated w) (hv:Separated v) {j k:ℕ} (pj:j≠0) (pk:k≠0)
    (ne:F.val '' trace w ≠ K.val '' trace v):
    inner ℂ (GermDiff.gauss F (loopState a j)) (GermDiff.gauss K (loopState b k))=0:=by
  change inner ℂ (GermDiff.U F (state w j)) (GermDiff.U K (state v k))=0
  by_cases h:F.val '' trace w⊆K.val '' trace v
  · exact inner_eq_zero_symm.mp (separated_images₁ K F v w k j pk hv (fun inc=>ne (h.antisymm inc)))
  · exact separated_images₁ F K w v j k pj hw h
#print axioms cycle_gauss
#print axioms distinct_traces
end LQG.Kinematics.Graph.Curved.Atlas.Cut
