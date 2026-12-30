import LQG.Kinematics.TranslatedWilsonCharacter
/-! An actual closed Wilson triangle at height z, with a compact-smooth
profile that is one at its entering vertex and zero at its other surface
vertex. Its Gauss-invariant state has a nontrivial, exactly computable
surface-flux characteristic function. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Probe
open MeasureTheory Spin SpinAxis Spatial Wilson
open scoped InnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false
def wall:Plane:=level 0 0
def letter (j:ℕ):C(SU2,ℂ):=⟨character j,(Dc j).matrix_trace⟩
def wave (z:ℝ) (j:ℕ):GlobalH:=Lp.compMeasurePreserving _ (faceLaw z) (ContinuousMap.toLp 2 H ℂ (letter j))
theorem wave_ae (z:ℝ) (j:ℕ) : ⇑(wave z j)=ᵐ[law] fun b=>character j (face z b) :=
  (Lp.coeFn_compMeasurePreserving _ (faceLaw z)).trans ((faceLaw z).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (letter j)))
theorem gauss (z:ℝ) (j:ℕ) : wave z j∈fixedSpace:=by
  intro g;apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (wave z j) (gauge_invariance g),(gauge_invariance g).quasiMeasurePreserving.ae_eq_comp (wave_ae z j),wave_ae z j] with a hv hg hw
  exact hv.trans (hg.trans ((character_gauge g z a j).trans hw.symm))
theorem bump (z:ℝ) : ∃a:Point→ℝ,ContDiff ℝ (⊤:ℕ∞) a ∧ HasCompactSupport a ∧ a (p₀ z)=1 ∧ a (p₂ z)=0 := by
  have ne:p₀ z≠p₂ z:=by intro eq;have h:=congrFun eq 1;norm_num [p₀,p₂] at h
  have nh:({p₂ z}:Set Point)ᶜ∈𝓝 (p₀ z):=isClosed_singleton.isOpen_compl.mem_nhds (by simpa using ne)
  obtain ⟨a,sub,cp,sm,_,one⟩:=exists_contDiff_tsupport_subset (n:=⊤) nh
  exact ⟨a,sm,cp,one,image_eq_zero_of_notMem_tsupport (fun h=>sub h (by simp))⟩

theorem move_face (z:ℝ) (h:Fields) (at₂:h (p₂ z)=1) (b:Frames) :
    face z (rotate wall h (field b))=h (p₀ z)*face z (field b) := by
  have p:wall (p₀ z)=0:=by simp [wall,p₀]
  have q:wall (p₁ z)=1:=by simp [wall,p₁]
  have r:wall (p₂ z)=0:=by simp [wall,p₂]
  have lhit:hit wall (p₀ z) (p₁ z)=p₀ z:=by simp [hit,p]
  have rhit:hit wall (p₁ z) (p₂ z)=p₂ z:=by simp [hit,q,r]
  rw [face,positive_crossing p.le (by linarith:0<wall (p₁ z)),lhit,unit,one_mul,negative_crossing (by linarith:0<wall (p₁ z)) r.le,rhit,at₂,inv_one,mul_one,unit,mul_one,
    same_side (show 0<wall (p₂ z) ↔ 0<wall (p₀ z) by rw [p,r])]
  simp [face,mul_assoc]
theorem move_face_ae (z:ℝ) (h:Fields) (at₂:h (p₂ z)=1) :
    ∀ᵐ c ∂law,face z (rotate wall h c)=h (p₀ z)*face z c := by
  have m:MeasurableSet {c:Segment→SU2|face z (rotate wall h c)=h (p₀ z)*face z c} :=
    measurableSet_eq_fun ((faceLaw z).measurable.comp (rotate_meas wall h)) (measurable_const.mul (faceLaw z).measurable)
  exact (ae_map_iff measurable_field.aemeasurable m).mpr (Filter.Eventually.of_forall (move_face z h at₂))
theorem response (z:ℝ) (j:ℕ) (h:Fields) (at₂:h (p₂ z)=1) :
    inner ℂ (wave z j) (U wall h (wave z j))=character j (h (p₀ z))/(j+1:ℂ) := by
  let F(g:SU2):=character j (h (p₀ z)*g)*star (character j g)
  have co:Continuous F:=((Dc j).matrix_trace.comp (continuous_const.mul continuous_id)).mul (Dc j).matrix_trace.star
  have hmap:=integral_map (faceLaw z).measurable.aemeasurable (co.aestronglyMeasurable (μ:=law.map (face z)))
  rw [(faceLaw z).map_eq] at hmap
  rw [L2.inner_def,←kernel j (h (p₀ z))]
  calc _=∫c,F (face z c) ∂law:=by
         apply integral_congr_ae
         filter_upwards [wave_ae z j,Lp.coeFn_compMeasurePreserving (wave z j) (flux_haar wall h),
           (flux_haar wall h).quasiMeasurePreserving.ae_eq_comp (wave_ae z j),move_face_ae z h at₂] with c w u v f
         change inner ℂ (wave z j c) (Lp.compMeasurePreserving _ _ (wave z j) c)=_
         rw [w,u,v];simp only [Function.comp_apply,f];rfl
       _=_:=hmap.symm
theorem magnetic_law (z:ℝ) (j:ℕ) (d:Point→Direction) (a:Point→ℝ) (a₀:a (p₀ z)=1) (a₂:a (p₂ z)=0) (t:ℝ) :
    inner ℂ (wave z j) (weighted wall d a t (wave z j))=(∑k:I j,Flux.oscillator (PW.magneticWeight j k) t)/(j+1:ℂ) := by
  rw [weighted,response _ _ _ (by simp [a₂,curve_zero]),a₀,one_mul,magnetic_sum]
#print axioms gauss
#print axioms bump
#print axioms magnetic_law
end LQG.Kinematics.Graph.PL.Surface.Probe
