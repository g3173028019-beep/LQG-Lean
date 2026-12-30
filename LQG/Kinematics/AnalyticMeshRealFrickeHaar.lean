import LQG.Kinematics.AnalyticMeshGaussFrickeMoments
import LQG.Kinematics.UnresolvedWilsonAffineHaarLaw
import LQG.Kinematics.UnresolvedWilsonSchurChannel
import LQG.Continuum.MatrixWeyl
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
/-! Pinned actual matrix-Haar law of the two-loop Fricke discriminator:
given the first loop, its conditional law is uniform on the interval
[0,4-(tr U)^2], including the central Dirac endpoint. Hence a genuinely
independent Haar cycle pair is nonabelian with probability one although
the reducible locus remains present in the full character space. -/
noncomputable section
namespace LQG.Kinematics.Graph.MeasuredFricke
open Set MeasureTheory LQG.Kinematics.PetalOrientation LQG.Kinematics.PetalOrientation.Spin.Central
open WilsonMatrix WilsonMatrix.HiddenLink
def gap (k:SU2):ℝ:=axialDiscriminant (code k).tr
def raw (k h:SU2):ℝ:=D (quaternion k) (quaternion h)
def trGap (k:SU2):gap k=4-k.val.trace.re*k.val.trace.re:=by simp [gap,axialDiscriminant,matrixTrace]
theorem raw_cont:Continuous (fun z:SU2×SU2=>raw z.1 z.2):=by
 dsimp [raw,D,Fricke.coordD,Fricke.defect,quaternion,code,codeM,Q.tr,Q.prod,V.dot];fun_prop
theorem fixed_cont (k:SU2):Continuous (raw k):=raw_cont.comp (continuous_const.prodMk continuous_id)
theorem fixed_law (k:SU2)(f:ℝ→ℝ)(hf:Continuous f):
 (∫h:SU2,f (raw k h) ∂H)=∫t in (0:ℝ)..1,f (gap k*t):=by
 obtain ⟨q,all⟩:=hopf_factor (quaternion k)
 let a:=fromUnit q.val q.property
 have kq:quaternion a=q:=Subtype.ext (fromUnit_code ..)
 let F:=fun t:ℝ=>f (gap k*(1-t))
 have c:Continuous F:=hf.comp (by fun_prop)
 have step (h:SU2):f (raw k h)=F (radial (a*h*a⁻¹)):=by
   apply congrArg f;unfold raw;rw [all,←polar_transfer,spin_mul,spin_mul,quaternion_inv,kq];rfl
 calc
  _=∫h:SU2,F (radial (a*h*a⁻¹)) ∂H:=integral_congr_ae (Filter.Eventually.of_forall step)
  _=∫h:SU2,F (radial h) ∂H:=by
     rw [integral_mul_left_eq_self (μ:=H) (fun u:SU2=>F (radial (u*a⁻¹))) a]
     exact integral_mul_right_eq_self (μ:=H) (fun u:SU2=>F (radial u)) a⁻¹
  _=∫t in (0:ℝ)..1,F t:=radial_uniform F c
  _=_:=by simpa only [F,sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) (f:=fun t=>f (gap k*t)) 1
def uniform:Measure ℝ:=volume.restrict (Ioc 0 1)
instance:IsFiniteMeasure uniform:=by unfold uniform;infer_instance
theorem common (k:SU2):H.map (raw k)=uniform.map (fun t=>gap k*t):=by
 apply ext_of_forall_integral_eq_of_IsFiniteMeasure
 intro f
 rw [integral_map (fixed_cont k).aemeasurable f.continuous.aestronglyMeasurable,integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
 simpa only [uniform,intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1)] using fixed_law k f f.continuous
theorem hopf_uniform:H.map radial=uniform:=by
 apply ext_of_forall_integral_eq_of_IsFiniteMeasure
 intro f;rw [integral_map radial_cont.aemeasurable f.continuous.aestronglyMeasurable]
 simpa [uniform,intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1)] using radial_uniform f f.continuous
theorem diffuse_axis:∀ᵐ k:SU2 ∂H,gap k≠0:=by
 have h:H {u:SU2|radial u=1}=0:=by
   calc _=H.map radial {1}:=(Measure.map_apply radial_cont.measurable (measurableSet_singleton _)).symm
        _=0:=by rw [hopf_uniform];simp [uniform]
 rw [ae_iff]
 apply measure_mono_null _ h;intro k z
 have hz:gap k=0:=Classical.not_not.mp z
 have center:(code k).v=V.zero:=(central_read (by intro a b eq;linarith) (quaternion k)).1 hz
 have n:=code_unit k
 rw [←polar_transfer];change (code k).s*(code k).s+(code k).v.x*(code k).v.x=1
 change (code k).s*(code k).s+(code k).v.dot (code k).v=1 at n
 rw [center,V.dot_zero] at n;rw [center];dsimp [V.zero];linarith
theorem diffuse_pair (k:SU2)(nz:gap k≠0):∀ᵐ h:SU2 ∂H,raw k h≠0:=by
 rw [ae_iff];change H {h|¬raw k h≠0}=0
 have sets:{h|¬raw k h≠0}=(raw k)⁻¹' {0}:=by ext h;simp
 rw [sets,←Measure.map_apply (fixed_cont k).measurable (measurableSet_singleton 0),common,Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
 have e:(fun x:ℝ=>gap k*x)⁻¹' {0}=({0}:Set ℝ):=by ext x;simp [nz]
 rw [e];simp [uniform]
theorem almost_irreducible:∀ᵐ p:SU2×SU2 ∂H.prod H,raw p.1 p.2≠0:=by
 apply (Measure.ae_prod_iff_ae_ae ((isClosed_eq raw_cont continuous_const).isOpen_compl.measurableSet)).2
 exact diffuse_axis.mono fun k=>diffuse_pair k
theorem schur_handle (n:ℕ)(k:SU2): (∫h:SU2,Spin.character n (h*k*h⁻¹*k⁻¹) ∂H)=
 (Spin.character n k/((n:ℂ)+1))*star (Spin.character n k):=by
 rw [show (∫h:SU2,Spin.character n (h*k*h⁻¹*k⁻¹) ∂H)=HiddenSchur.channel k (Spin.character n) k⁻¹ from rfl,HiddenSchur.spectral]
 have eq:Spin.character n k⁻¹=star (Spin.character n k):=by
   rw [Spin.character,Spin.Dinv];simp [Spin.character,Matrix.trace_star]
 rw [eq]
theorem all_spin (n:ℕ):
 (∫k:SU2,(∫h:SU2,Spin.character n (h*k*h⁻¹*k⁻¹) ∂H) ∂H)=1/((n:ℂ)+1):=by
 simp_rw [schur_handle]
 have rearr (k:SU2):Spin.character n k/((n:ℂ)+1)*star (Spin.character n k)=
    (1/((n:ℂ)+1))*(Spin.character n k*star (Spin.character n k)):=by ring
 simp_rw [rearr];rw [integral_const_mul,Spin.character_orthonormal];simp
#print axioms fixed_law
#print axioms almost_irreducible
#print axioms all_spin
end LQG.Kinematics.Graph.MeasuredFricke
