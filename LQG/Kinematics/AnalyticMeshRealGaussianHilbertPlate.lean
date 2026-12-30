import LQG.Kinematics.AnalyticMeshRealStableHilbertTests
import LQG.Kinematics.AnalyticMeshRealRelativeWilsonMixing
import Mathlib.MeasureTheory.Function.L2Space
/-! Center the characteristic multiplier by its ACTUAL finite-mesh
mean. Its centered vector tends weakly to zero in the full, generally
nonseparable AL Hilbert space, not only in the closed span of rational
coordinate lattice functions. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
open Set MeasureTheory Filter
open scoped Topology ComplexConjugate
open LQG.Kinematics.AnalyticMesh.ManifoldReal LQG.Kinematics.AnalyticMesh.FaceElimination
open Noise (X Xmeas)
abbrev Dom:=Arc Three→SU2
abbrev Hstate:=Lp ℂ 2 (law (M:=Three))
def wave (t:ℝ)(k:ℕ)(A:Dom):ℂ:=phase t (X k A)
def mean (t:ℝ)(k:ℕ):ℂ:=∫A,wave t k A ∂law
def centeredWave (t:ℝ)(k:ℕ)(A:Dom):ℂ:=wave t k A-mean t k
theorem wave_meas (t:ℝ)(k:ℕ):Measurable (wave t k):=(phase_cont t).measurable.comp (Xmeas k)
theorem centered_meas (t:ℝ)(k:ℕ):Measurable (centeredWave t k):=(wave_meas t k).sub measurable_const
theorem wave_int (t:ℝ)(k:ℕ):Integrable (wave t k) law:=
 (integrable_const (1:ℝ)).mono' (wave_meas t k).aestronglyMeasurable (Eventually.of_forall (fun _=>(unit_phase ..).le))
theorem mean_bound (t:ℝ)(k:ℕ):‖mean t k‖≤1:=by
 calc _≤∫A,‖wave t k A‖ ∂law:=norm_integral_le_integral_norm _
      _=1:=by simp [wave,unit_phase]
theorem center_bound (t:ℝ)(k:ℕ)(A):‖centeredWave t k A‖≤2:=by
 exact (norm_sub_le ..).trans (by rw [show ‖wave t k A‖=1 from unit_phase ..];linarith [mean_bound t k])
theorem center_zero (t:ℝ)(k:ℕ):(∫A,centeredWave t k A ∂law)=0:=by
 unfold centeredWave;rw [integral_sub (wave_int t k) (integrable_const _),integral_const,probReal_univ,one_smul];change mean t k-mean t k=0;exact sub_self _
theorem lp (t:ℝ)(n:ℕ):MemLp (centeredWave t n) 2 law:=
 MemLp.of_bound (centered_meas t n).aestronglyMeasurable 2 (Eventually.of_forall (center_bound t n))
def vector (t:ℝ)(k:ℕ):Hstate:=(lp t k).toLp _
theorem rep (t:ℝ)(k:ℕ):⇑(vector t k)=ᵐ[law]centeredWave t k:=(lp t k).coeFn_toLp
theorem vb (t:ℝ)(k:ℕ):‖vector t k‖≤2:=by
 have b:=eLpNorm_le_of_ae_bound (p:=2) (centered_meas t k).aestronglyMeasurable (Eventually.of_forall (center_bound t k))
 simp only [measure_univ,ENNReal.one_rpow,one_mul] at b
 rw [vector,Lp.norm_toLp];simpa using (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) b)
theorem corr (t:ℝ)(l:ℕ):
 Tendsto (fun k=>inner ℂ (vector t l) (vector t k)) atTop (𝓝 0):=by
 let F:=fun y:Grid.Faces (l+1)→SU2=>conj (phase t (Noise.linear (fun _=>pitch l) y)-mean t l)
 have c:Continuous F:=Complex.continuous_conj.comp (((phase_cont t).comp (Noise.linear_cont _)).sub continuous_const)
 have bd (z):‖F z‖≤2:=by dsimp [F];rw [Complex.norm_conj];exact (norm_sub_le ..).trans (by rw [unit_phase];linarith [mean_bound t l])
 have means:(∫A,F (unit_mesh l A) ∂law)=0:=by
   change (∫A,conj (centeredWave t l A) ∂law)=0;rw [integral_conj,center_zero];simp
 have h:=old_decouples l t 2 F c bd means
 have id (k):inner ℂ (vector t l) (vector t k)=(∫A,phase t (X k A)*F (unit_mesh l A) ∂law):=by
   rw [L2.inner_def];have ae:(fun A=>inner ℂ (vector t l A) (vector t k A))=ᵐ[law](fun A=>wave t k A*F (unit_mesh l A)-mean t k*F (unit_mesh l A)):=by
     filter_upwards [rep t l,rep t k] with A el ek;rw [RCLike.inner_apply,el,ek];change (wave t k A-mean t k)*_=_
     rw [sub_mul];rfl
   have adj:=c.measurable.comp (unit_joint l).measurable
   have b:Integrable (fun A=>F (unit_mesh l A)) law:= (unit_joint l).integrable_comp_of_integrable
     (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
   have first:Integrable (fun A=>wave t k A*F (unit_mesh l A)) law:=(integrable_const (2:ℝ)).mono'
     ((wave_meas t k).mul adj).aestronglyMeasurable (Eventually.of_forall (fun A=>by rw [norm_mul,show ‖wave t k A‖=1 from unit_phase ..,one_mul];exact bd _))
   rw [integral_congr_ae ae,integral_sub first (b.const_mul _),integral_const_mul,means,mul_zero,sub_zero];rfl
 simpa only [id] using h
theorem weak (t:ℝ)(u:Hstate):Tendsto (fun k=>inner ℂ u (vector t k)) atTop (𝓝 0):=
 LQG.Kinematics.AnalyticMesh.StableHilbert.all _ 2 (by norm_num) (vb t) (corr t) u
theorem square_test (t:ℝ)(ρ:Dom→ℂ)(q:MemLp (fun A=>conj (ρ A)) 2 law):
 Tendsto (fun k=>∫A,centeredWave t k A*ρ A ∂law) atTop (𝓝 0):=by
 let u:=q.toLp _
 have h:=weak t u
 have id (k):inner ℂ u (vector t k)=(∫A,centeredWave t k A*ρ A ∂law):=by
   rw [L2.inner_def];apply integral_congr_ae;filter_upwards [q.coeFn_toLp,rep t k] with A a b
   rw [RCLike.inner_apply,a,b];simp
 simpa only [id] using h
#print axioms corr
#print axioms weak
#print axioms square_test
end LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
