import LQG.Continuum.AxisGlue
/-! Exact central face subdivision for finite SU(2) character weights.
Classify fixed points of this restricted convolution, not 4D spin-foam RG. -/
noncomputable section
open Real Polynomial MeasureTheory intervalIntegral
open scoped Interval BigOperators
namespace LQG.Continuum.Weyl

def packet (N : ℕ) (c : ℕ → ℝ) (b : ℝ) : ℝ := ∑ k ∈ Finset.range N, c k * char k b
def classGlue (N : ℕ) (c d : ℕ → ℝ) (a : ℝ) : ℝ :=
  pair (packet N c) (fun b => ∑ k ∈ Finset.range N, d k * axisMean k a b)

theorem packet_cont (N : ℕ) (c : ℕ → ℝ) : Continuous (packet N c) := by
  unfold packet
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (char_continuous k))

theorem pair_packet (N : ℕ) (c : ℕ → ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    pair (packet N c) f = ∑ k ∈ Finset.range N, c k * pair (char k) f := by
  unfold pair packet
  have h (t : ℝ) : (∑ k ∈ Finset.range N, c k*char k t)*f t*(Real.sin t)^2 =
       ∑ k ∈ Finset.range N, c k*(char k t*f t*(Real.sin t)^2) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [intervalIntegral.integral_congr (fun t _ => h t), intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro k _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (((char_continuous k).mul hf).mul (Real.continuous_sin.pow 2))

theorem pair_packet_char (N k : ℕ) (c : ℕ → ℝ) :
    pair (packet N c) (char k) = if k<N then c k else 0 := by
  rw [pair_packet _ _ _ (char_continuous k)]
  simp [char_orthogonal, mul_ite, Finset.sum_ite_eq', Finset.mem_range]

private theorem comm_pair (f g : ℝ → ℝ) : pair f g = pair g f := by
  unfold pair
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- Exact spectrum of central face subdivision from the relative-axis and Weyl
integrals; the dimension k+1 divides the product of the character coefficients. -/
theorem class_glue_spectrum (N : ℕ) (c d : ℕ → ℝ) (a : ℝ) :
    classGlue N c d a = packet N (fun k => c k*d k/((k:ℝ)+1)) a := by
  let dc : ℕ → ℝ := fun k => d k * char k a / ((k:ℝ)+1)
  have han : (fun b => ∑ k ∈ Finset.range N, d k * axisMean k a b) = packet N dc := by
    funext b
    unfold packet
    apply Finset.sum_congr rfl
    intro k _
    dsimp [dc]
    field_simp [show (k:ℝ)+1 ≠ 0 by positivity]
    linear_combination d k * axis_character k a b
  rw [classGlue, han, pair_packet N c _ (packet_cont _ _)]
  conv_rhs => unfold packet
  apply Finset.sum_congr rfl
  intro k hk
  rw [comm_pair, pair_packet_char, ite_eq_left (Finset.mem_range.mp hk)]
  dsimp [dc]
  ring

/-- A finite character weight is unchanged by two-face central Haar gluing iff it
keeps entire representation channels with coefficient dim(k) and zeroes the rest. -/
theorem central_fixed_point_iff (N : ℕ) (c : ℕ → ℝ) :
    (∀ a, classGlue N c c a = packet N c a) ↔
      ∀ k, k<N → c k = 0 ∨ c k = (k:ℝ)+1 := by
  constructor
  · intro hc k hk
    have he : packet N (fun i => c i*c i/((i:ℝ)+1)) = packet N c := by
      funext a
      simpa only [class_glue_spectrum] using hc a
    have hs := congrArg (fun f => pair f (char k)) he
    simp only [pair_packet_char, ite_eq_left hk] at hs
    have hd : (k:ℝ)+1 ≠ 0 := by positivity
    field_simp [hd] at hs
    have hz : c k*(c k-((k:ℝ)+1))=0 := by linarith
    exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp
  · intro hc a
    rw [class_glue_spectrum]
    unfold packet
    apply Finset.sum_congr rfl
    intro k hk
    rcases hc k (Finset.mem_range.mp hk) with h | h
    · simp [h]
    · have hd : (k:ℝ)+1 ≠ 0 := by positivity
      simp [h,hd]

#print axioms class_glue_spectrum
#print axioms central_fixed_point_iff
end LQG.Continuum.Weyl
