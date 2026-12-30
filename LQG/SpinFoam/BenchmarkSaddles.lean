import LQG.SpinFoam.BenchmarkBalance
import LQG.SpinFoam.ParityOrbits

/-! Full stationary configurations of one nondegenerate Lorentzian 5:2
simplex. This proves existence, exact boost phases and inequivalence, not
uniqueness or the stationary-phase remainder. -/
namespace LQG.SpinFoam.Benchmark
open Complex Finset
open scoped BigOperators
noncomputable section

theorem stationary (γ : ℝ) : StationaryData (shiftLabel γ 0 data) data := by
  refine ⟨data_maximal,fun e => (wedge e).critical,balance,?_⟩
  intro a k
  simp [boost_shift_decomposition,balance]

theorem cosh_face_log (e : Face) : Real.cosh (logRatio data e)=cFace e := by
  rw [data_log,Real.cosh_log (eigen_pos _),eigen_inv,eigenRatio]
  ring

theorem sinh_face_log (e : Face) : Real.sinh (logRatio data e)=sFace e := by
  rw [data_log,Real.sinh_log (eigen_pos _),eigen_inv,eigenRatio]
  ring

theorem signed_rapidities (e : Face) : logRatio data e=signedAtlas e := by
  have H : Real.arcosh (cFace e)=|logRatio data e| := by
    rw [←cosh_face_log,←Real.cosh_abs (logRatio data e),Real.arcosh_cosh (abs_nonneg _)]
  by_cases b : baseClass e
  · have hs : 0<logRatio data e := Real.sinh_pos_iff.mp (by rw [sinh_face_log,sFace,if_pos b];unfold sBase;positivity)
    simpa [cFace,signedAtlas,b,abs_of_pos hs,cBase,aBoost] using H.symm
  · have hs : logRatio data e<0 := Real.sinh_neg_iff.mp (by rw [sinh_face_log,sFace,if_neg b];unfold sSide;have hs := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3);linarith)
    rw [abs_of_neg hs] at H
    simp [cFace,b,cSide] at H
    change _=ite (baseClass e) _ _
    rw [if_neg b]
    unfold bBoost
    linarith

theorem at_least_two (γ : ℝ) :
    StationaryData (shiftLabel γ 0 data) data ∧ StationaryData (shiftLabel γ 0 data) (parityData data) ∧
    ¬Nonempty (EquivWitness data (parityData data)) := by
  refine ⟨stationary γ,inequivalent_stationary_mate (stationary γ) ?_⟩
  let e : Face := ⟨(0,1),by decide⟩
  refine ⟨e,ne_of_gt (Real.sinh_pos_iff.mp ?_)⟩
  rw [sinh_face_log,show sFace e=sBase from rfl]
  unfold sBase;positivity

theorem trueFrequency (γ : ℝ) :
    ∑ e,shiftLabel γ 0 data e*logRatio data e=γ*(20*aBoost-12*bBoost) := by
  simp_rw [shiftLabel,add_zero,data_j,signed_rapidities,mul_assoc]
  rw [←Finset.mul_sum,reggeFrequency]

theorem paired_value (γ : ℝ) :
    labelledVertex (shiftLabel γ 0 data) (parityData data)=
      exp (↑(-2*(γ*(20*aBoost-12*bBoost)))*I)*labelledVertex (shiftLabel γ 0 data) data := by
  rw [paired_vertex_phase _ _ (stationary γ).spinor,trueFrequency]

#print axioms at_least_two
#print axioms signed_rapidities
#print axioms paired_value
end
end LQG.SpinFoam.Benchmark
