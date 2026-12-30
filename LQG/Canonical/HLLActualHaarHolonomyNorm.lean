import LQG.Canonical.HLLActualGaugeHolonomyCovariance
import LQG.Kinematics.VectorFlux

/-! True original holonomy entries are bounded multipliers of norm
at most 1 on normalized Haar L², and the fundamental angular
insertion is bounded independently of every spin. -/
namespace LQG.Canonical.HLLActualHaarHolonomyNorm
open MeasureTheory Matrix
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.HLLActualGaussSpinCore HLLActualHaarHolonomyWord
open HLLActualGaugeHolonomyCovariance
noncomputable section
variable {E : Type} [Fintype E]

theorem unitary_entry_le (g : SU2) (i j : Fin 2) : ‖g.val i j‖≤1 := by
  have h := Matrix.mem_unitaryGroup_iff'.1
    (Matrix.specialUnitaryGroup_le_unitaryGroup g.property)
  have hj := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A j j) h
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fin.sum_univ_two,Matrix.one_apply,if_pos rfl] at hj
  have hk := congrArg Complex.re hj
  have hc (z : ℂ) : (star z*z).re=‖z‖^2 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re,hc,if_true,Complex.one_re] at hk
  fin_cases i
  · change ‖g.val 0 j‖≤1
    nlinarith [sq_nonneg ‖g.val 1 j‖, norm_nonneg (g.val 0 j)]
  · change ‖g.val 1 j‖≤1
    nlinarith [sq_nonneg ‖g.val 0 j‖, norm_nonneg (g.val 1 j)]

theorem multiplier_bound (m f : C(E→SU2,ℂ)) (c : ℝ)
    (hc : ∀ a, ‖m a‖≤c) :
    ‖embed (m*f)‖≤c*‖embed f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar E) (m*f),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar E) f] with a ha hb
  rw [ha,hb]
  change ‖m a*f a‖≤c*‖f a‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc a) (norm_nonneg _)

theorem entry_norm (e : E) (i j : Fin 2) (x : preCore (E:=E)) :
    ‖((entryWord e i j).forward x : Space E)‖≤‖x.val‖ := by
  rw [entry_rep e i j x (reprCore x) (reprCore_embed x),←reprCore_embed x]
  simpa using multiplier_bound (edgeEntry E e i j) (reprCore x) 1
    (fun a => unitary_entry_le (a e) i j)

theorem entry_adj_norm (e : E) (i j : Fin 2) (x : preCore (E:=E)) :
    ‖((entryWord e i j).backward x : Space E)‖≤‖x.val‖ := by
  rw [adj_entry_rep e i j x (reprCore x) (reprCore_embed x),←reprCore_embed x]
  simpa using multiplier_bound (star (edgeEntry E e i j)) (reprCore x) 1
    (fun a => by change ‖star ((a e).val i j)‖≤1; simpa using unitary_entry_le (a e) i j)

open LQG.Kinematics.Graph.VectorFlux LQG.Kinematics.Graph.SpinAxis

theorem insertion_bound (η : Endpoint) (d : Direction) (g : SU2) (i j : Fin 2) :
    ‖insertion η d g i j‖≤∑ k : Fin 2,∑ l : Fin 2,‖generator d k l‖ := by
  cases η with
  | source =>
    simp only [insertion,Matrix.mul_apply]
    calc
      _≤∑ k : Fin 2,‖generator d i k*g.val k j‖ := norm_sum_le _ _
      _≤∑ k : Fin 2,‖generator d i k‖ := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        simpa using mul_le_mul_of_nonneg_left (unitary_entry_le g k j) (norm_nonneg (generator d i k))
      _≤_ := Finset.single_le_sum (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (Finset.mem_univ i)
  | target =>
    simp only [insertion,Matrix.neg_apply,norm_neg,Matrix.mul_apply]
    calc
      _≤∑ k : Fin 2,‖g.val i k*generator d k j‖ := norm_sum_le _ _
      _≤∑ k : Fin 2,‖generator d k j‖ := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        simpa using mul_le_mul_of_nonneg_right (unitary_entry_le g i k) (norm_nonneg (generator d k j))
      _≤_ := by
        apply Finset.sum_le_sum
        intro k _
        exact Finset.single_le_sum (fun _ _=>norm_nonneg _) (Finset.mem_univ j)

#print axioms unitary_entry_le
#print axioms entry_norm
#print axioms entry_adj_norm
#print axioms insertion_bound
end
end LQG.Canonical.HLLActualHaarHolonomyNorm
