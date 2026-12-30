import LQG.SpinFoam.RepairPrincipalMagneticFrame
import LQG.SpinFoam.MagneticBasisTransport

/-! The literal compact Hopf section in the affine plane and the
original principal series homogeneous multiplier. These are actual
L²(C) vectors, and the lowest column agrees exactly with the earlier
physical normalized magnetic basis. -/
noncomputable section
set_option maxHeartbeats 350000
namespace LQG.SpinFoam.CompactCarrierChart
open Complex Matrix MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.Magnetic
open scoped Matrix ComplexConjugate

def radius (z:ℂ) : ℝ := Real.sqrt (1+‖z‖^2)
theorem radius_pos (z:ℂ) : 0<radius z := Real.sqrt_pos.2 (by positivity)
def chartUnit (z:ℂ) : Spinor := ((1:ℂ)/(radius z:ℂ),z/(radius z:ℂ))
theorem chartUnit_unit (z:ℂ) : sizeSq (chartUnit z)=1 := by
  have hp:0<1+‖z‖^2 := by positivity
  have hs:radius z^2=1+‖z‖^2 := Real.sq_sqrt hp.le
  unfold chartUnit sizeSq
  simp only [normSq_div,normSq_one,normSq_ofReal, normSq_eq_norm_sq z,hs]
  field_simp [hp.ne']
  rw [hs,div_self hp.ne']

def chartLift (z:ℂ) : SU2 := Edge.lift (chartUnit z) (chartUnit_unit z)

theorem chartLift_continuous : Continuous chartLift := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have hrC : Continuous (fun z:ℂ=>(radius z:ℂ)) := Complex.continuous_ofReal.comp hr
  have hne (z:ℂ) : (radius z:ℂ)≠0 := by exact_mod_cast (radius_pos z).ne'
  have h1 : Continuous (fun z:ℂ=>(1:ℂ)/(radius z:ℂ)) := continuous_const.div₀ hrC hne
  have h2 : Continuous (fun z:ℂ=>z/(radius z:ℂ)) := continuous_id.div₀ hrC hne
  have h0 : Continuous (fun z:ℂ=>(radius z:ℂ)⁻¹) := by simpa [one_div] using h1
  have h3 : Continuous (fun z:ℂ=>star z/(radius z:ℂ)) := continuous_star.div₀ hrC hne
  unfold chartLift Edge.lift
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [chartUnit] <;> first | exact h0 | exact h2 | exact h3 | exact h3.neg | exact h2.star.neg | exact h1.star

def rawColumn (l:ℕ) (p:ℝ) (i j:I l) (z:ℂ) : ℂ :=
  phaseWeight p (1+‖z‖^2)*D l (chartLift z) i j
theorem rawColumn_cont (l:ℕ) (p:ℝ) (i j:I l) : Continuous (rawColumn l p i j) := by
  have hphase : Continuous (fun z:ℂ=>phaseWeight p (1+‖z‖^2)) := by
    have hA : Continuous (fun z:ℂ=>1+‖z‖^2) := by fun_prop
    have hAn (z:ℂ) : 1+‖z‖^2≠0 := by positivity
    have hL := (hA.log hAn).const_mul p
    have hE : Continuous (fun z:ℂ=>Complex.exp ((↑(p*Real.log (1+‖z‖^2)):ℂ)*Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hL).mul continuous_const)
    exact hE.div₀ (Complex.continuous_ofReal.comp hA) (fun z=>by exact_mod_cast hAn z)
  exact hphase.mul (((Dc l).comp chartLift_continuous).matrix_elem i j)

theorem magneticEntry_bound (l:ℕ) (g:SU2) (i j:I l) : ‖D l g i j‖≤1 := by
  have hh:=congrArg (fun M:Matrix (I l) (I l) ℂ=>M j j) (Dstar l g)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at hh
  have hm : (∑ k:I l,‖D l g k j‖^2)=1 := by
    have he:=congrArg Complex.re hh
    rw [Complex.re_sum] at he
    simp only [Complex.star_def,←normSq_eq_conj_mul_self,ofReal_re,normSq_eq_norm_sq,one_re] at he
    exact he
  have hi : ‖D l g i j‖^2≤∑ k:I l,‖D l g k j‖^2 :=
    Finset.single_le_sum (s:=Finset.univ) (f:=fun k:I l=>‖D l g k j‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i)
  rw [hm] at hi
  nlinarith [norm_nonneg (D l g i j)]

/-- Each true higher compact matrix column extends to an actual
principal plane L² vector under the original homogeneous multiplier. -/
theorem rawColumn_mem (l:ℕ) (p:ℝ) (i j:I l) : MemLp (rawColumn l p i j) 2 volume := by
  apply (chartMagRaw_mem 0 p 0).mono (rawColumn_cont l p i j).aestronglyMeasurable
  filter_upwards with z
  have h:=magneticEntry_bound l (chartLift z) i j
  simp only [rawColumn,chartMagRaw,pow_zero,mul_one,div_one,norm_mul]
  calc
    ‖phaseWeight p (1+‖z‖^2)‖*‖D l (chartLift z) i j‖≤‖phaseWeight p (1+‖z‖^2)‖*1 :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _=_ := by simp

def chartColumn (l:ℕ) (p:ℝ) (i j:I l) : Lp ℂ 2 (volume:Measure ℂ) :=
  ((Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi:ℝ):ℂ) • (rawColumn_mem l p i j).toLp _

theorem actual_lowest_column_formula (n:ℕ) (k:I n) (z:ℂ) :
    D n (chartLift z) k 0=
      (Real.sqrt (n.choose k):ℝ)*z^k.val/(radius z:ℂ)^n := by
  rw [highest_column,chartLift,ray_lift]
  unfold coherentColumn chartUnit
  have hr : (radius z:ℂ)≠0 := by exact_mod_cast (radius_pos z).ne'
  simp only [div_pow,one_pow]
  calc
    _=(Real.sqrt (n.choose k):ℝ)*z^k.val/((radius z:ℂ)^(n-k.val)*(radius z:ℂ)^k.val) := by ring
    _=_ := by rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)]

theorem chart_raw_lowest_match (n:ℕ) (p:ℝ) (k:I n) (z:ℂ) :
    rawColumn n p k 0 z=(Real.sqrt (n.choose k):ℝ)*chartMagRaw n p k z := by
  rw [rawColumn,actual_lowest_column_formula]
  unfold chartMagRaw radius
  ring

/-- The compact chart's lowest column is exactly the previous actual
physical magnetic L²(C) state, with no change of phase or measure
normalization. -/
theorem chart_lowest_matches (n:ℕ) (p:ℝ) (k:I n) :
    chartColumn n p k 0=minimalMagnetic n p k := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul ((Real.sqrt ((n:ℝ)+1)/Real.sqrt Real.pi:ℝ):ℂ)
      ((rawColumn_mem n p k 0).toLp _), MemLp.coeFn_toLp (rawColumn_mem n p k 0),
      minimalMagnetic_ae n p k] with z h1 h2 h3
  change chartColumn n p k 0 z=minimalMagnetic n p k z
  simp only [Pi.smul_apply,smul_eq_mul] at h1
  rw [chartColumn,h1,h2,h3,chart_raw_lowest_match]
  have hn : ((Real.sqrt ((n:ℝ)+1)/Real.sqrt Real.pi:ℝ):ℂ) * (Real.sqrt (n.choose k):ℝ)
      =(chartMagNorm n k:ℂ) := by
    unfold chartMagNorm
    have hr : Real.sqrt ((n:ℝ)+1)/Real.sqrt Real.pi * Real.sqrt (n.choose k:ℝ) =
      Real.sqrt (((n:ℝ)+1)*(n.choose k:ℝ)/Real.pi) := by
      rw [Real.sqrt_div (by positivity : 0≤((n:ℝ)+1)*(n.choose k:ℝ)),
        Real.sqrt_mul (show 0≤(n:ℝ)+1 by positivity)]
      ring
    exact_mod_cast hr
  rw [←mul_assoc,hn]

#print axioms rawColumn_mem
#print axioms chart_lowest_matches
end LQG.SpinFoam.CompactCarrierChart
