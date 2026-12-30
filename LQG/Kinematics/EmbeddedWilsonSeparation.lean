import LQG.Kinematics.MovingTraceCovariance
/-! Normalized matrix characters on actual embedded holonomy words.
If the interior of each source arc is private within the first path,
any point of its trace missed by a second compact path forces the
nonzero-spin Wilson overlap to vanish. The paths may overlap elsewhere. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut
open PL Set Filter MeasureTheory MeasureTheory.Measure GermDiff
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
def Inside (e:Piece) (q:ℝ):Prop:=e.s<q ∧ q<e.t ∨ e.t<q ∧ q<e.s
def Separated (w:List Piece):Prop:=(∀e∈w,e.s≠e.t) ∧
  ∀a e b,w=a++e::b→∀q,Inside e q→point e.c q∉trace a ∧ point e.c q∉trace b
theorem exposed (w:List Piece) (hw:Separated w) {K:Set Point} (closed:IsClosed K) (miss:¬trace w⊆K):
    ∃a e b,w=a++e::b ∧ ∃q,Inside e q ∧ point e.c q∉trace a ∧ point e.c q∉trace b ∧ point e.c q∉K:=by
  obtain ⟨x,mem,out⟩:=Set.not_subset.mp miss;obtain ⟨e,he,t,ht,rfl⟩:=mem
  have ne:=hw.1 e he
  have find:∃q∈Ioo (min e.s e.t) (max e.s e.t),point e.c q∉K:=by
    by_contra! h
    have inc:Ioo (min e.s e.t) (max e.s e.t)⊆(point e.c) ⁻¹' K:=h
    have cl:=closure_minimal inc (closed.preimage (Symmetry.point_cont e.c))
    rw [closure_Ioo (min_lt_max.mpr ne).ne] at cl;exact out (cl ht)
  obtain ⟨q,hq,away⟩:=find;obtain ⟨a,b,wEq,_⟩:=List.eq_append_cons_of_mem he
  have inside:Inside e q:=by
    rcases le_total e.s e.t with h|h
    · exact Or.inl (by simpa only [min_eq_left h,max_eq_right h,Set.mem_Ioo] using hq)
    · exact Or.inr (by simpa only [min_eq_right h,max_eq_left h,Set.mem_Ioo] using hq)
  exact ⟨a,e,b,wEq,q,inside,(hw.2 a e b wEq q inside).1,(hw.2 a e b wEq q inside).2,away⟩
def f (w:List Piece) (j:ℕ) (z:Pin.Seed):ℂ:=Spin.character j (word w z)
theorem memLp (w:List Piece) (j:ℕ):MemLp (f w j) 2 Pin.NZLaw:=
  MemLp.of_bound (((Curved.letter j).continuous.measurable.comp (word_meas w)).aestronglyMeasurable) ‖Curved.letter j‖
    (Eventually.of_forall (fun z=>(Curved.letter j).norm_coe_le_norm (word w z)))
def wave (w:List Piece) (j:ℕ):Pin.Wave:=(memLp w j).toLp _
def state (w:List Piece) (j:ℕ):Hilbert:=Pin.lift (wave w j)
theorem val_wave (w:List Piece) (j:ℕ):⇑(wave w j)=ᵐ[Pin.NZLaw] f w j:=(memLp w j).coeFn_toLp
theorem transport (F:GermDiff.spatial) (w:List Piece) (j:ℕ):GermDiff.U F (state w j)=state (moved F w) j:=by
  apply Pin.view.injective;rw [GermDiff.natural,state,state,Pin.view_lift,Pin.view_lift];apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (wave w j) (GermDiff.seedLaw F),
    (GermDiff.seedLaw F).quasiMeasurePreserving.ae_eq_comp (val_wave w j),val_wave (moved F w) j] with z a b c
  exact a.trans (b.trans ((congrArg (Spin.character j) (moved_word F w z).symm).trans c.symm))
theorem character_orthogonal (w v:List Piece) (j k:ℕ) (nz:j≠0) (hw:Separated w) (miss:¬trace w⊆trace v):
    inner ℂ (state w j) (state v k)=0:=by
  obtain ⟨a,e,b,rfl,q,inside,l,r,away⟩:=exposed w hw (trace_compact v).isClosed miss
  let u:=a++e::b
  have mp:=private_field (atCut e.c q) (word v) (word u) (word_meas v) (word_meas u)
    (kept _ _ (avoids away)) (Haar_crossing _ (avoids l) (avoids r) e (inner_cross inside))
  let ν:=Pin.NZLaw.map (word v);let C:=fun p:SU2×SU2=>Spin.character k p.1*star (Spin.character j p.2)
  have cm:Measurable C:=(((Curved.letter k).continuous.comp continuous_fst).mul ((Curved.letter j).continuous.comp continuous_snd).star).measurable
  have h:=integral_map (μ:=Pin.NZLaw) mp.measurable.aemeasurable cm.aestronglyMeasurable
  rw [mp.map_eq] at h
  have conjInt:(∫x,star (Spin.character j x) ∂H)=star (∫x,Spin.character j x ∂H):=integral_conj
  change inner ℂ (Pin.lift (wave u j)) (Pin.lift (wave v k))=0
  rw [Pin.lift.inner_map_map,L2.inner_def]
  calc _=∫z,C (word v z,word u z) ∂Pin.NZLaw:=by
         apply integral_congr_ae;filter_upwards [val_wave u j,val_wave v k] with z a b
         rw [a,b,RCLike.inner_apply];rfl
       _=∫p,C p ∂(ν.prod H):=h.symm
       _=0:=by change (∫p,Spin.character k p.1*star (Spin.character j p.2) ∂(ν.prod H))=0
               rw [integral_prod_mul (μ:=ν) (ν:=H) (Spin.character k) (fun h=>star (Spin.character j h)),conjInt,Spin.single_leg_selection,if_neg nz,star_zero,mul_zero]
#print axioms exposed
#print axioms transport
#print axioms character_orthogonal
end LQG.Kinematics.Graph.Curved.Atlas.Cut
