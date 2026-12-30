import LQG.SpinFoam.QuantizedReggeVertex
/-! The finite principal-label shift is a smooth unitary amplitude on the
actual joint Haar×CP¹ chart, not a change to the leading stationary action.
This identifies the local exponent for arbitrary boundary shape and δₑ,
including Martinon arXiv:2612.32464 §8.2 (8.5) with δₑ=γη. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Set Finset MeasureTheory AngularTriangle.Projective.Resolved Filter Matrix
open scoped ContDiff Topology
noncomputable section
variable (S:CriticalConfiguration)
def drifting(p d:Face→ℝ)(m:ℕ)(e:Face):ℝ:=p e+d e/(m:ℝ)
def chartAngle(e:Face)(q:LieDomain):ℝ:=Real.log (sizeSq (S.ends e q).2 / sizeSq (S.ends e q).1)
def insertion(d:Face→ℝ)(q:LieDomain):ℂ:=exp (↑(∑e,d e*S.chartAngle e q)*I)
attribute [local irreducible] ends ray movingFrame
lemma chartAngle_smooth(e:Face):ContDiff ℝ ∞ (S.chartAngle e):=by
  have NN:ContDiff ℝ ∞ sizeSq:=(normSqS.comp contDiff_fst).add (normSqS.comp contDiff_snd)
  have nz(q:LieDomain):(S.ends e q).1≠(0,0) ∧ (S.ends e q).2≠(0,0):=by rw [S.true_spins];exact ⟨transport_ne_zero _ (S.true_ray_ne e q),transport_ne_zero _ (S.true_ray_ne e q)⟩
  have A:=NN.comp (S.all_ends e).fst;have B:=NN.comp (S.all_ends e).snd
  apply (B.div A (fun q=>(sizeSq_pos (nz q).1).ne')).log
  intro q;exact (div_pos (sizeSq_pos (nz q).2) (sizeSq_pos (nz q).1)).ne'
lemma insertion_smooth(d:Face→ℝ):ContDiff ℝ ∞ (S.insertion d):=by
  have sm:ContDiff ℝ ∞ (fun q:LieDomain=>∑e,d e*S.chartAngle e q):=ContDiff.sum (s:=univ) (fun e _=>contDiff_const.mul (S.chartAngle_smooth e))
  exact ((Complex.ofRealCLM.contDiff.comp sm).mul contDiff_const).cexp
lemma chartAngle_zero(e:Face):S.chartAngle e 0=logRatio S.D e:=by
  obtain ⟨c,cn,rz⟩:=S.same_ray e
  have F(i:Tet):S.M i 0=(S.D.frame i).valᴴ:=by have t:=S.M_line i (0:LieDomain) 0;simpa only [zero_smul,common_origin] using t
  simp only [chartAngle,ends,F,adj_action,rz,transport_scale,sizeSq_scale,logRatio]
  rw [mul_div_mul_left _ _ (Complex.normSq_pos.mpr cn).ne']
lemma insertion_zero(d:Face→ℝ):S.insertion d 0=exp (↑(∑e,d e*logRatio S.D e)*I):=by simp only [insertion,chartAngle_zero]
lemma insertion_unit(d:Face→ℝ)(q:LieDomain):‖S.insertion d q‖=1:=Complex.norm_exp_ofReal_mul_I _
lemma shifted_kernel(p d:Face→ℝ)(m:ℕ)(mp:0 < m)(q:LieDomain):S.scaledKernel (drifting p d m) m q=S.insertion d q*S.scaledKernel p m q:=by
  have M:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr mp.ne'
  have eq(e:Face):(m:ℝ)*drifting p d m e=m*p e+d e:=by unfold drifting;field_simp [M]
  have one(e:Face):fieldK (S.D.twoSpin e*m) ((m:ℝ)*drifting p d m e) (S.D.front e) (S.D.back e) (S.ends e q)=
      exp (↑(d e*S.chartAngle e q)*I)*fieldK (S.D.twoSpin e*m) ((m:ℝ)*p e) (S.D.front e) (S.D.back e) (S.ends e q):=by rw [eq];exact split_phase ..
  simp only [scaledKernel,one,prod_mul_distrib,insertion,←Complex.exp_sum,←sum_mul,←Complex.ofReal_sum]
lemma shifted_local(p d:Face→ℝ)(m:ℕ)(mp:0 < m)(A:LieDomain→ℂ):
    (labelledVertex (drifting p d m) S.D)^m*S.bareLocal (drifting p d m) A m=(labelledVertex p S.D)^m*S.bareLocal p (fun q=>S.insertion d q*A q) m:=by
  have unit(b:Face→ℝ):labelledVertex b S.D≠0:=norm_ne_zero_iff.mp (by rw [S.phase_unit];norm_num)
  rw [bareLocal,bareLocal,←integral_const_mul,←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro q
  dsimp only;rw [S.shifted_kernel p d m mp];field_simp [unit p,unit (drifting p d m)] <;>ring
#print axioms insertion_zero
#print axioms shifted_local
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
