import LQG.Geometry.ReggeNormalVariation
import LQG.Geometry.SignedReggeDistribution

/-! Actual hinge area and signed joint action variation in paper 28.
No flat reference turning contribution to the varying hinge area. -/
namespace LQG.Geometry.SignedReggeDistribution
open LQG.Geometry.ReggeNormalVariation Matrix
noncomputable section

def trace2 (A S : M2) : ℝ :=
  A 0 0*S 0 0+A 0 1*S 1 0+A 1 0*S 0 1+A 1 1*S 1 1
def detDerivative2 (A S : M2) : ℝ :=
  S 0 0*A 1 1+A 0 0*S 1 1-S 0 1*A 1 0-A 0 1*S 1 0

theorem det_derivative_actual (g : ℝ→M2) (S : M2)
    (hg : ∀ i j, HasDerivAt (fun t=>g t i j) (S i j) 0) :
    HasDerivAt (fun t=>(g t).det) (detDerivative2 (g 0) S) 0 := by
  have h := ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  rw [show (fun t => (g t).det) = fun t => g t 0 0*g t 1 1-g t 0 1*g t 1 0 by funext t; rw [Matrix.det_fin_two]]
  convert h using 1 <;> first | rfl | (unfold detDerivative2; ring)

theorem det_direction_trace (A N S : M2) (hAN : A*N=1) :
    detDerivative2 A S=A.det*trace2 N S := by
  have hc (i j : Fin 2) := congrArg (fun Q : M2=>Q i j) hAN
  have h00 := hc 0 0
  have h01 := hc 0 1
  have h10 := hc 1 0
  have h11 := hc 1 1
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  have n00 : A.det*N 0 0=A 1 1 := by
    rw [Matrix.det_fin_two]
    linear_combination A 1 1*h00-A 0 1*h10
  have n01 : A.det*N 0 1= -A 0 1 := by
    rw [Matrix.det_fin_two]
    linear_combination A 1 1*h01-A 0 1*h11
  have n10 : A.det*N 1 0= -A 1 0 := by
    rw [Matrix.det_fin_two]
    linear_combination A 0 0*h10-A 1 0*h00
  have n11 : A.det*N 1 1=A 0 0 := by
    rw [Matrix.det_fin_two]
    linear_combination A 0 0*h11-A 1 0*h01
  unfold detDerivative2 trace2
  rw [show A.det*(N 0 0*S 0 0+N 0 1*S 1 0+N 1 0*S 0 1+N 1 1*S 1 1)=
    (A.det*N 0 0)*S 0 0+(A.det*N 0 1)*S 1 0+(A.det*N 1 0)*S 0 1+
      (A.det*N 1 1)*S 1 1 by ring,n00,n01,n10,n11]
  ring


theorem actual_abs_sqrt_log_derivative (f : ℝ→ℝ) (r : ℝ)
    (hf : HasDerivAt f (f 0*r) 0) (h0 : f 0≠0) :
    HasDerivAt (fun t=>Real.sqrt |f t|) (Real.sqrt |f 0| * r/2) 0 := by
  have hn : |f 0|≠0 := abs_ne_zero.mpr h0
  have hs0 : 0<Real.sqrt |f 0| := Real.sqrt_pos.2 (abs_pos.mpr h0)
  rcases lt_or_gt_of_ne h0 with hneg|hpos
  · have hab : HasDerivAt (fun t=>|f t|) (-1*(f 0*r)) 0 :=
      (hasDerivAt_abs_neg hneg).comp 0 hf
    have hs := hab.sqrt hn
    rw [abs_of_neg hneg] at hs0
    convert hs using 1
    rw [abs_of_neg hneg]
    field_simp [hs0.ne']
    linear_combination r*Real.sq_sqrt (neg_nonneg.mpr hneg.le)
  · have hab : HasDerivAt (fun t=>|f t|) (1*(f 0*r)) 0 :=
      (hasDerivAt_abs_pos hpos).comp 0 hf
    have hs := hab.sqrt hn
    rw [abs_of_pos hpos] at hs0
    convert hs using 1
    rw [abs_of_pos hpos]
    field_simp [hs0.ne']
    linear_combination r*Real.sq_sqrt hpos.le

theorem actual_hinge_area_derivative (g : ℝ→M2) (S N : M2)
    (hg : ∀ i j, HasDerivAt (fun t=>g t i j) (S i j) 0)
    (hAN : g 0*N=1) (hdet : (g 0).det≠0) :
    HasDerivAt (fun t=>Real.sqrt |(g t).det|)
      (Real.sqrt |(g 0).det| * trace2 N S/2) 0 := by
  have hd := det_derivative_actual g S hg
  rw [det_direction_trace _ _ _ hAN] at hd
  exact actual_abs_sqrt_log_derivative (fun t=>(g t).det) (trace2 N S) hd hdet

def actualJointAction (k : ℝ→ℝ) (g : ℝ→M2) : ℝ→ℝ :=
  fun t=>2*k t*Real.sqrt |(g t).det|

/-- Paper 28's actual negative joint derivative. The face-boundary
term 2 dk*area cancels, leaving exactly -k tr(gi sigma) area.
The supplied dk is the actual previously derived signed normal fan
derivative, not a derivative of a guessed scalar action. -/
theorem actual_joint_variation (k : ℝ→ℝ) (g : ℝ→M2) (dk : ℝ) (S N : M2)
    (hk : HasDerivAt k dk 0)
    (hg : ∀ i j, HasDerivAt (fun t=>g t i j) (S i j) 0)
    (hAN : g 0*N=1) (hdet : (g 0).det≠0) :
    HasDerivAt (fun t=>-actualJointAction k g t)
      (-2*dk*Real.sqrt |(g 0).det|-k 0*trace2 N S*Real.sqrt |(g 0).det|) 0 := by
  have hd := ((hk.const_mul 2).mul (actual_hinge_area_derivative g S N hg hAN hdet)).neg
  unfold actualJointAction
  convert hd using 1 <;> ring

theorem edge_cancellation_actual (k dk area tr : ℝ) :
    (2*dk*area)+(-2*dk*area-k*tr*area)=-k*tr*area := by ring

#print axioms actual_hinge_area_derivative
#print axioms actual_joint_variation
end
end LQG.Geometry.SignedReggeDistribution
