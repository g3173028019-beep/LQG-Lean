import LQG.Kinematics.AnalyticMeshFaceWilsonVariance
import LQG.Kinematics.AnalyticMeshRealPhysicalFaceGrid
import LQG.Kinematics.PolymerWilsonReferenceRealHaar
import LQG.Continuum.MatrixWeyl
import Mathlib.Probability.Moments.Variance
/-! Pinned transfer to the actual adjacent-face AL matrices. The
quadratic averages do not assume anything about correlations between
different n×n meshes. All moments refer to the same continuum AL law. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate
open MeasureTheory ProbabilityTheory Set
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination
open LQG.Continuum.MatrixClass (su2HalfTr continuous_su2HalfTr su2HalfTr_mem_Icc)
variable {K:Type}[Fintype K]
def weighted (w:K→ℝ)(p:K→SU2):ℝ:=∑i,w i*su2HalfTr (p i)
theorem weighted_cont (w:K→ℝ):Continuous (weighted w):=by
 unfold weighted;apply continuous_finset_sum;intro i _;exact continuous_const.mul (continuous_su2HalfTr.comp (continuous_apply i))
theorem single: (∫p,su2HalfTr p ∂H)=0 ∧ (∫p,(su2HalfTr p)^2 ∂H)=1/4:=by
 have h:=PetalOrientation.WilsonReference.Fund.SmallLoop.first_two MaterialWilson.realReference
 change (∫p,su2HalfTr p ∂H)=0 ∧ 4*(∫p,su2HalfTr p*su2HalfTr p ∂H)=1 at h
 refine ⟨h.1,?_⟩;simp_rw [pow_two];linarith [h.2]
theorem finite_plate_moments (w:K→ℝ):
 (∫p,weighted w p ∂graphHaar K)=0 ∧ (∫p,(weighted w p)^2 ∂graphHaar K)=(∑i,w i^2)/4:=by
 have cont (i:K):Continuous (fun p:K→SU2=>w i*su2HalfTr (p i)):=continuous_const.mul (continuous_su2HalfTr.comp (continuous_apply i))
 have mean:(∫p,weighted w p ∂graphHaar K)=0:=by
   unfold weighted;rw [integral_finsetSum _ (fun i _=>(cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
   apply Finset.sum_eq_zero;intro i _;rw [integral_const_mul]
   have h: (∫p:K→SU2,su2HalfTr (p i) ∂graphHaar K)=(∫q,su2HalfTr q ∂H):=(measurePreserving_eval (fun _:K=>H) i).integral_comp continuous_su2HalfTr.aestronglyMeasurable
   rw [h,single.1,mul_zero]
 have l:MemLp su2HalfTr 2 H:=continuous_su2HalfTr.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have vx:variance su2HalfTr H=1/4:=by rw [variance_eq_sub l];simpa only [Pi.pow_apply,single.1,single.2,zero_pow,Nat.ofNat_ne_zero,sub_zero]
 have b (i:K):MemLp (fun q:SU2=>w i*su2HalfTr q) 2 H:=(continuous_const.mul continuous_su2HalfTr).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have total:=variance_sum_pi (μ:=fun _:K=>H) b
 change variance (weighted w) (graphHaar K)=_ at total
 simp_rw [variance_const_mul,vx] at total
 have lp:MemLp (weighted w) 2 (graphHaar K):=(weighted_cont w).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 rw [variance_eq_sub lp,mean] at total
 refine ⟨mean,?_⟩
 simp only [Pi.pow_apply,zero_pow,Nat.ofNat_ne_zero,sub_zero] at total
 rw [total,Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring
def fluct (k:ℕ)(A:Arc Three→SU2):ℝ:=weighted (K:=Grid.Faces (k+1)) (fun _=>(pitch k)^2) (unit_mesh k A)
def defect (k:ℕ)(A:Arc Three→SU2):ℝ:=1-fluct k A
theorem fluct_meas (k:ℕ):Measurable (fluct k):=(weighted_cont _).measurable.comp (unit_joint k).measurable
theorem fluct_ell2 (k:ℕ): (∫A,(fluct k A)^2 ∂law)=1/(4*(k+1:ℝ)^2):=by
 let w:=fun _:Grid.Faces (k+1)=>(pitch k)^2
 have moments:=finite_plate_moments w
 have E:(∫A,(fluct k A)^2 ∂law)=(∫p,(weighted w p)^2 ∂graphHaar (Grid.Faces (k+1))):=
   (unit_joint k).integral_comp ((weighted_cont w).pow 2).aestronglyMeasurable
 rw [E,moments.2];simp [w,Grid.Faces,pitch,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
 push_cast;field_simp <;> ring
theorem bounded (k:ℕ)(A:Arc Three→SU2):|fluct k A|≤1:=by
 let w:ℝ:=(pitch k)^2
 have each (i:Grid.Faces (k+1)):|w*su2HalfTr (unit_mesh k A i)|≤w:=by
   rw [abs_mul,abs_of_nonneg (sq_nonneg _)];exact mul_le_of_le_one_right (sq_nonneg _) (abs_le.mpr (su2HalfTr_mem_Icc _))
 calc |fluct k A|≤∑i:Grid.Faces (k+1),|w*su2HalfTr (unit_mesh k A i)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_i:Grid.Faces (k+1),w:=Finset.sum_le_sum (fun i _=>each i)
      _=1:=by simp [w,Grid.Faces,pitch];push_cast;field_simp <;> ring
#print axioms finite_plate_moments
#print axioms fluct_ell2
end LQG.Kinematics.Graph.ManifoldAL.Plate
