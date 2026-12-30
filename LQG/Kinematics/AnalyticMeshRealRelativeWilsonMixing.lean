import LQG.Kinematics.AnalyticMeshRealObservedWilsonLoss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! Mixed characteristic function on the same AL field. Freezing an
old finite-resolution gauge observable costs at most its sup norm
times |t| gcd(n,m)/n when comparing a centered observer to zero. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
open Set MeasureTheory Filter
open scoped Topology
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination
open Noise (linear linear_cont X Xmeas)
attribute [local instance] Classical.propDecidable Classical.decEq
def phase (t x:ℝ):ℂ:=Complex.exp ((t*x:ℝ)*Complex.I)
theorem phase_cont (t:ℝ):Continuous (phase t):=
 Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
theorem unit_phase (t x:ℝ):‖phase t x‖=1:=Complex.norm_exp_ofReal_mul_I _
theorem chord (t x y:ℝ):‖phase t x-phase t y‖≤|t|*|x-y|:=by
 have eq:phase t x-phase t y=phase t y*(phase t (x-y)-1):=by
   rw [mul_sub,mul_one];congr 1;unfold phase;rw [←Complex.exp_add];congr 1;push_cast;ring
 rw [eq,norm_mul,unit_phase,one_mul,←abs_mul]
 unfold phase;rw [mul_comm _ Complex.I];exact Complex.norm_exp_I_mul_ofReal_sub_one_le
private theorem intC {T:Type}[TopologicalSpace T][CompactSpace T][MeasurableSpace T][OpensMeasurableSpace T]
 {G:Type}[NormedAddCommGroup G]{μ:Measure T}[IsFiniteMeasureOnCompacts μ]{f:T→G}(h:Continuous f):Integrable f μ:=
 h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem kept_meas (k l:ℕ):Measurable (kept k l):=(linear_cont _).measurable.comp (measurable_fst.comp (doubled k l).measurable)
theorem observed_factor (k l:ℕ)(t:ℝ)(F:(Grid.Faces (l+1)→SU2)→ℂ)(c:Continuous F):
 (∫A,phase t (kept k l A)*F (unit_mesh l A) ∂law)=
    (∫A,phase t (kept k l A) ∂law)*(∫A,F (unit_mesh l A) ∂law):=by
 let U:=fun x:Good (k+1) (l+1)→SU2=>phase t (linear (fun _=>pitch k) x)
 let V:=fun y:old (k+1) (l+1)→SU2=>F (oldMesh y)
 have u:Continuous U:=(phase_cont t).comp (linear_cont _)
 have v:Continuous V:=c.comp oldMesh_cont
 have lhs:(fun A=>phase t (kept k l A)*F (unit_mesh l A))=ᵐ[law](fun A=>U (small k l A)*V (remembered k l A)):=by
   filter_upwards [old_faces k l] with A eq;change _=_*F _;rw [eq];rfl
 have prev:(fun A=>F (unit_mesh l A))=ᵐ[law](V∘remembered k l):=by
   filter_upwards [old_faces k l] with A eq;exact congrArg F eq.symm
 have joint:=(doubled k l).integral_comp ((u.comp continuous_fst).mul (v.comp continuous_snd)).aestronglyMeasurable
 have one:=((measurePreserving_fst (μ:=graphHaar (Good (k+1) (l+1))) (ν:=graphHaar (old (k+1) (l+1)))).comp (doubled k l)).integral_comp u.aestronglyMeasurable
 have two:=((measurePreserving_snd (μ:=graphHaar (Good (k+1) (l+1))) (ν:=graphHaar (old (k+1) (l+1)))).comp (doubled k l)).integral_comp v.aestronglyMeasurable
 rw [integral_congr_ae lhs,integral_congr_ae prev]
 change (∫A,U (small k l A)*V (remembered k l A) ∂law)=
   (∫A,U (small k l A) ∂law)*(∫A,V (remembered k l A) ∂law)
 rw [joint,one,two,integral_prod_mul]
theorem centered (k l:ℕ)(t M:ℝ)(F:(Grid.Faces (l+1)→SU2)→ℂ)(c:Continuous F)(bound:∀z,‖F z‖≤M)
 (mean:(∫A,F (unit_mesh l A) ∂law)=0):
 ‖∫A,phase t (X k A)*F (unit_mesh l A) ∂law‖≤|t|*M*rms k l:=by
 let Z:=fun A:Arc Three→SU2=>F (unit_mesh l A)
 let Y:=fun A:Arc Three→SU2=>phase t (X k A)
 let V:=fun A:Arc Three→SU2=>phase t (kept k l A)
 have mz:Measurable Z:=c.measurable.comp (unit_joint l).measurable
 have my:Measurable Y:=(phase_cont t).measurable.comp (Xmeas k)
 have mv:Measurable V:=(phase_cont t).measurable.comp (kept_meas k l)
 have pos:0≤M:=(norm_nonneg (F (fun _=>1))).trans (bound _)
 have bnd (u:(Arc Three→SU2)→ℂ)(me:Measurable u)(units:∀A,‖u A‖=1):Integrable (fun A=>u A*Z A) law:=
   (integrable_const M).mono' (me.mul mz).aestronglyMeasurable (Filter.Eventually.of_forall (fun A=>by rw [norm_mul,units,one_mul];exact bound _))
 have iy:=bnd Y my (fun _=>unit_phase ..);have iv:=bnd V mv (fun _=>unit_phase ..)
 have zer:(∫A,V A*Z A ∂law)=0:=by rw [observed_factor k l t F c,mean,mul_zero]
 have intD:Integrable (fun A=>|discard k l A|) law:=(anchor_law k l).integrable_comp_of_integrable (intC (linear_cont _).abs)
 have pt (A):‖Y A*Z A-V A*Z A‖≤(|t|*M)*|discard k l A|:=by
   rw [←sub_mul,norm_mul]
   have q:=chord t (X k A) (kept k l A)
   rw [←parts k l A,add_sub_cancel_left] at q
   calc _≤(|t|*|discard k l A|)*M:=mul_le_mul q (bound _) (norm_nonneg _) (by positivity)
        _=_:=by ring
 have major:=norm_integral_le_integral_norm (fun A=>Y A*Z A-V A*Z A) (μ:=law)
 have h:=integral_mono (iy.sub iv).norm (intD.const_mul _) pt
 rw [integral_sub iy iv,zer,sub_zero] at major;rw [integral_const_mul] at h
 exact (major.trans h).trans (mul_le_mul_of_nonneg_left (control k l) (by positivity))
theorem old_decouples (l:ℕ)(t M:ℝ)(F:(Grid.Faces (l+1)→SU2)→ℂ)(c:Continuous F)(bound:∀z,‖F z‖≤M)
 (mean:(∫A,F (unit_mesh l A) ∂law)=0):
 Tendsto (fun k=>∫A,phase t (X k A)*F (unit_mesh l A) ∂law) atTop (𝓝 0):=by
 have pos:0≤M:=(norm_nonneg (F (fun _=>1))).trans (bound _)
 apply tendsto_zero_iff_norm_tendsto_zero.mpr
 apply squeeze_zero (fun k=>norm_nonneg _) (fun k=>(centered k l t M F c bound mean).trans
   (mul_le_mul_of_nonneg_left (small_rms k l) (by positivity)))
 have h:Tendsto pitch atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 simpa [mul_assoc] using (tendsto_const_nhds (x:=|t|*M*(l+1:ℝ))).mul h
#print axioms centered
#print axioms old_decouples
end LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
