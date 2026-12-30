import LQG.Kinematics.AnalyticMeshRealPlateFourthMoments
import LQG.Kinematics.AnalyticMeshRealPlatePhysicalCross
/-! A distributional Gaussian limit is not a realization of the same
white noise on the original AL sample. In fact any distinct pair of
integer regulators stays apart with probability at least 1/48 at the
fixed threshold one; the proof never assumes independence across n. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Noise
open MeasureTheory Set
open LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination
open LQG.Continuum.MatrixClass (su2HalfTr_mem_Icc)
attribute [local instance] Classical.propDecidable
def term (k:ℕ)(f:Grid.Faces (k+1))(A:Arc Three→SU2):ℝ:=pitch k*raw (unit_mesh k A f)
theorem term_meas (k:ℕ)(f:Grid.Faces (k+1)):Measurable (term k f):=
 measurable_const.mul (raw_cont.measurable.comp ((measurable_pi_apply f).comp (unit_joint k).measurable))
theorem term_bound (k:ℕ)(f:Grid.Faces (k+1))(A):|term k f A|≤2*pitch k:=by
 simp only [term,raw,abs_mul,abs_of_nonneg (pitch_pos k).le,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
 have t:=abs_le.mpr (su2HalfTr_mem_Icc (unit_mesh k A f));nlinarith [mul_le_mul_of_nonneg_left t (pitch_pos k).le]
private theorem int_bnd {f:(Arc Three→SU2)→ℝ}(m:Measurable f)(D:ℝ)(b:∀x,|f x|≤D):Integrable f law:=
 (integrable_const D).mono' m.aestronglyMeasurable (Filter.Eventually.of_forall b)
theorem uncorrelated {k l:ℕ}(ne:k≠l):(∫A,X k A*X l A ∂law)=0:=by
 let Z:=fun (i:Grid.Faces (k+1))(j:Grid.Faces (l+1))(A:Arc Three→SU2)=>term k i A*term l j A
 have int (i j):Integrable (Z i j) law:=int_bnd ((term_meas k i).mul (term_meas l j)) _ (fun A=>by
   change |term k i A*term l j A|≤_;rw [abs_mul];exact mul_le_mul (term_bound k i A) (term_bound l j A) (abs_nonneg _) (by positivity))
 have zero (i j):(∫A,Z i j A ∂law)=0:=by
   have eq (A):Z i j A=(pitch k*pitch l)*(raw (unit_mesh k A i)*raw (unit_mesh l A j)):=by dsimp [Z,term];ring
   simp_rw [eq];rw [integral_const_mul,Common.physical_cross ne i j,mul_zero]
 have product (A):X k A*X l A=∑i,∑j,Z i j A:=by
   simp only [X,macroscopic,linear,Finset.sum_mul,Finset.mul_sum,Z,term]
 simp_rw [product];rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>int i j))]
 apply Finset.sum_eq_zero;intro i _;rw [integral_finsetSum _ (fun j _=>int i j)];simp [zero]
theorem times (k:ℕ)(A):X k A=(2*(k+1:ℝ))*fluct k A:=by
 unfold X macroscopic linear fluct weighted raw;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;unfold pitch;field_simp <;> ring
theorem second (k:ℕ):(∫A,(X k A)^2 ∂law)=1:=by
 simp_rw [times,mul_pow,integral_const_mul,fluct_ell2];field_simp <;> ring
theorem Xmeas (k:ℕ):Measurable (X k):=by
 rw [show X k=(fun A=>(2*(k+1:ℝ))*fluct k A) from funext (times k)];exact measurable_const.mul (fluct_meas k)
theorem Xbound (k:ℕ)(A):|X k A|≤2*(k+1:ℝ):=by
 rw [times,abs_mul,abs_of_nonneg (by positivity:0≤2*(k+1:ℝ))]
 exact mul_le_of_le_one_right (by positivity) (Plate.bounded k A)
private theorem moments_int (k p:ℕ):Integrable (fun A=>(X k A)^p) law:=int_bnd ((Xmeas k).pow_const _) _ (fun A=>by
 rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (Xbound k A) _)
def far (k l:ℕ):Set (Arc Three→SU2):={A|1<(X k A-X l A)^2}
theorem gap {k l:ℕ}(ne:k≠l):1/48≤law.real (far k l):=by
 let D:=fun A=>X k A-X l A
 have md:Measurable D:=(Xmeas k).sub (Xmeas l)
 have di (p:ℕ):Integrable (fun A=>(D A)^p) law:=int_bnd (md.pow_const _) _ (fun A=>by
   rw [abs_pow];apply pow_le_pow_left₀ (abs_nonneg _);exact (show |D A|≤|X k A|+|X l A| by simpa [D,sub_eq_add_neg] using abs_add_le (X k A) (-X l A)).trans (add_le_add (Xbound k A) (Xbound l A)))
 have mix:=int_bnd ((Xmeas k).mul (Xmeas l)) _ (fun A=>by rw [abs_mul];exact mul_le_mul (Xbound k A) (Xbound l A) (abs_nonneg _) (by positivity))
 have dsquare:(∫A,(D A)^2 ∂law)=2:=by
   have e (A):(D A)^2=(X k A)^2+(X l A)^2-2*(X k A*X l A):=by dsimp [D];ring
   simp_rw [e];rw [integral_sub ((moments_int k 2).add (moments_int l 2)) (mix.const_mul 2),
     integral_add (moments_int k 2) (moments_int l 2),integral_const_mul,second,second,uncorrelated ne];ring
 have four:(∫A,(D A)^4 ∂law)≤48:=by
   have pt (A):(D A)^4≤8*((X k A)^4+(X l A)^4):=by simpa [D,PlateHaar.fourth,pow_succ] using PlateHaar.fourth_difference (X k A) (X l A)
   have bound:=integral_mono (di 4) (((moments_int k 4).add (moments_int l 4)).const_mul 8) pt
   rw [integral_const_mul,integral_add (moments_int k 4) (moments_int l 4),channel_four,channel_four] at bound
   linarith [sq_nonneg (pitch k),sq_nonneg (pitch l)]
 have event:MeasurableSet (far k l):=measurableSet_lt measurable_const (md.pow_const 2)
 let I:=(far k l).indicator (fun _=>(1:ℝ))
 have i:Integrable I law:=(integrable_const 1).indicator event
 have ei:(∫A,I A ∂law)=law.real (far k l):=by
   change (∫A,(far k l).indicator (fun _=>(1:ℝ)) A ∂law)=_;rw [integral_indicator event];simp [Measure.real]
 have pt (A):96*(D A)^2≤(96+(D A)^4)+2304*I A:=by
   simpa [I,far,D,Set.indicator,PlateHaar.fourth,pow_succ] using PlateHaar.clipped (D A)
 have major:=integral_mono ((di 2).const_mul 96) (((integrable_const 96).add (di 4)).add (i.const_mul 2304)) pt
 rw [integral_const_mul,dsquare,integral_add ((integrable_const 96).add (di 4)) (i.const_mul 2304),
   integral_add (integrable_const 96) (di 4),integral_const_mul,ei,integral_const,probReal_univ,one_smul] at major
 have separ:=PlateHaar.probability_gap _ _ four major;linarith
#print axioms uncorrelated
#print axioms gap
end LQG.Kinematics.Graph.ManifoldAL.Plate.Noise
