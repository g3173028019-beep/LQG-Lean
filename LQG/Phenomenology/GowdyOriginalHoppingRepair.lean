import LQG.Phenomenology.GowdyOriginalTriadTailRepair
import LQG.Phenomenology.GowdyAdaptiveWeightRepair

/-! Original scheme-A positive-lattice hopping and the occupation-adaptive
Jacobi conjugate's actual hopping coefficients. The linear Carleman majorants
are derived from the source inverse cube-root coefficient, including the
exact first semilattice site. -/
namespace LQG.Phenomenology.GowdyOriginalHoppingRepair
open GowdyOriginalTriadTailRepair
open scoped BigOperators

/-- Source App.C positive v function g(v), including absolute signs. -/
noncomputable def triadG (v : ℝ) : ℝ :=
  1/Real.sqrt (abs (cubeRoot (abs (1+1/v))-cubeRoot (abs (1-1/v))))

lemma root_difference_pos (v : ℝ) (hv : 0 < v) :
    0 < cubeRoot (abs (1+1/v))-cubeRoot (abs (1-1/v)) := by
  have hi : 0 < 1/v := by positivity
  have hlt : abs (1-1/v) < abs (1+1/v) := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1+1/v),abs_lt]
    constructor <;> linarith
  exact sub_pos.mpr (Real.rpow_lt_rpow (abs_nonneg _) hlt (by norm_num : 0 < (1/3:ℝ)))

theorem triadG_pos (v : ℝ) (hv : 0 < v) : 0 < triadG v := by
  unfold triadG
  exact one_div_pos.mpr (Real.sqrt_pos.2 (abs_pos.mpr (root_difference_pos v hv).ne'))

/-- The source g(v)^2≤3v inequality from the exact cube-root identity.
The loose 3 is obtained without replacing either cube root by an
asymptotic expansion. -/
theorem triadG_squared_bound (v : ℝ) (hv : 1 ≤ v) : triadG v^2 ≤ 3*v := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hi : 0 < 1/v := by positivity
  have hi1 : 1/v ≤ 1 := by apply (div_le_iff₀ hv0).2; simpa using hv
  let a := cubeRoot (1+1/v)
  let c := cubeRoot (1-1/v)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by linarith) _
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by linarith) _
  have hd : 0 < a-c := sub_pos.mpr (Real.rpow_lt_rpow (by linarith) (show 1-1/v<1+1/v by linarith) (by norm_num : 0<(1/3:ℝ)))
  have hca : a^3 = 1+1/v := cubeRoot_cube _ (by linarith)
  have hcc : c^3 = 1-1/v := cubeRoot_cube _ (by linarith)
  have hfac : (a-c)*(a^2+a*c+c^2)=2/v := by
    calc
      (a-c)*(a^2+a*c+c^2)=a^3-c^3 := by ring
      _ = 2/v := by rw [hca,hcc]; ring
  have ha1 : a ≤ 2 := by
    calc
      a ≤ (2:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hc1 : c ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  have ha2 : a^2 ≤ 2 := by
    calc
      a^2 = (1+1/v)^(2/3:ℝ) := cubeRoot_sq _ (by linarith)
      _ ≤ (2:ℝ)^(2/3:ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hc2 : c^2 ≤ 1 := by simpa using pow_le_pow_left₀ hc0 hc1 2
  have hac : a*c ≤ 2 := by simpa using mul_le_mul ha1 hc1 hc0 (by norm_num : 0≤(2:ℝ))
  have hden : a^2+a*c+c^2 ≤ 6 := by linarith
  unfold triadG
  rw [abs_of_nonneg (by linarith : 0≤1+1/v), abs_of_nonneg (by linarith : 0≤1-1/v)]
  change (1/Real.sqrt |a-c|)^2 ≤ 3*v
  rw [abs_of_nonneg hd.le, div_pow, one_pow, Real.sq_sqrt hd.le]
  have hidentity : 1/(a-c) = v*(a^2+a*c+c^2)/2 := by
    field_simp [hd.ne']
    have h := congrArg (fun z : ℝ => v*z) hfac
    rw [mul_div_cancel₀ _ hv0.ne'] at h
    nlinarith
  rw [hidentity]
  nlinarith [mul_le_mul_of_nonneg_left hden hv0.le]

/-- Original phase-gauged positive hopping f₊=2g(v)g(v+2).
κ is the original nonzero transverse prefactor. -/
noncomputable def hop (κ ε : ℝ) (n : ℕ) : ℝ :=
  2*κ*triadG (volume ε n)*triadG (volume ε n+2)

theorem hop_positive (κ ε : ℝ) (n : ℕ) (hκ : 0 < κ) (hε : 0 < ε) : 0 < hop κ ε n := by
  unfold hop
  exact mul_pos (mul_pos (mul_pos (by norm_num) hκ) (triadG_pos _ (volume_pos ε n hε)))
    (triadG_pos _ (by linarith [volume_pos ε n hε]))

theorem original_hop_linear (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, hop κ ε n ≤ C*x n := by
  let C := hop κ ε 0 + 18*κ
  have hC : 0 < C := by dsimp [C]; linarith [hop_positive κ ε 0 hκ hε]
  refine ⟨C,hC,fun n => ?_⟩
  by_cases hz : n=0
  · subst n
    rw [show x 0=1 by norm_num [x],mul_one]
    dsimp [C]
    linarith
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hv : 1 ≤ volume ε n := by unfold volume; linarith
  have hv2 : 1 ≤ volume ε n+2 := by linarith
  have hs1 := triadG_squared_bound _ hv
  have hs2 := triadG_squared_bound _ hv2
  have hs : 2*triadG (volume ε n)*triadG (volume ε n+2) ≤ 6*(volume ε n+1) := by
    nlinarith [sq_nonneg (triadG (volume ε n)-triadG (volume ε n+2))]
  have hvx : volume ε n+1 ≤ 3*x n := by unfold volume x; linarith [show (0:ℝ) ≤ (n:ℝ) by positivity]
  calc
    hop κ ε n = κ*(2*triadG (volume ε n)*triadG (volume ε n+2)) := by unfold hop; ring
    _ ≤ κ*(6*(volume ε n+1)) := mul_le_mul_of_nonneg_left hs hκ.le
    _ ≤ 18*κ*x n := by nlinarith [mul_le_mul_of_nonneg_left hvx hκ.le]
    _ ≤ C*x n := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (hop_positive κ ε 0 hκ hε).le)
      (zero_le_one.trans (x_one_le n))

/-- The actual original volume log-current coefficient b_n. -/
noncomputable def logHop (κ ε : ℝ) (n : ℕ) : ℝ :=
  hop κ ε n*(Real.log (x n+1)-Real.log (x n))

lemma logHop_difference (n : ℕ) :
    0 < Real.log (x n+1)-Real.log (x n) ∧
    Real.log (x n+1)-Real.log (x n) ≤ 1/x n := by
  have hx : 0 < x n := zero_lt_one.trans_le (x_one_le n)
  rw [← Real.log_div (by positivity : x n+1≠0) hx.ne']
  have he : (x n+1)/x n = 1+1/x n := by field_simp [hx.ne'] <;> ring
  rw [he]
  exact ⟨Real.log_pos (by linarith [show 0 < 1/x n by positivity]),
    Real.log_one_add_le_self (by linarith [show 0 < 1/x n by positivity])⟩

noncomputable def adaptiveHop (κ ε E : ℝ) (n : ℕ) : ℝ :=
  logHop κ ε n*(GowdyAdaptiveWeightRepair.w (x n) E+GowdyAdaptiveWeightRepair.w (x n+1) E)/2

/-- The actual adaptive d_n has a positive linear Carleman bound uniformly
in the full occupation energy E≥0. -/
theorem adaptive_hop_linear (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : ℝ, 0 ≤ E → ∀ n : ℕ,
      0 < adaptiveHop κ ε E n ∧ adaptiveHop κ ε E n ≤ C*x n := by
  obtain ⟨M,hM,hMbound⟩ := original_hop_linear κ ε hκ hε hε'
  refine ⟨2*M, by linarith, ?_⟩
  intro E hE n
  have hx1 := x_one_le n
  have hx := zero_lt_one.trans_le hx1
  have hhop := hop_positive κ ε n hκ hε
  have hd := logHop_difference n
  have hbp : 0 < logHop κ ε n := mul_pos hhop hd.1
  have hb : logHop κ ε n ≤ M := by
    calc
      logHop κ ε n ≤ hop κ ε n*(1/x n) := mul_le_mul_of_nonneg_left hd.2 hhop.le
      _ ≤ (M*x n)*(1/x n) := mul_le_mul_of_nonneg_right (hMbound n) (by positivity)
      _ = M := by field_simp [hx.ne']
  have hw1 : 0 < GowdyAdaptiveWeightRepair.w (x n) E :=
    Real.log_pos (by linarith [GowdyAdaptiveWeightRepair.t_pos hx hE])
  have hw2 : 0 < GowdyAdaptiveWeightRepair.w (x n+1) E :=
    Real.log_pos (by linarith [GowdyAdaptiveWeightRepair.t_pos (by positivity : 0<x n+1) hE])
  have hw1b := (GowdyAdaptiveWeightRepair.actual_w_g_bounds (x n) E hx1 hE).2.2.2
  have hw2b := (GowdyAdaptiveWeightRepair.actual_w_g_bounds (x n+1) E (by linarith) hE).2.2.2
  have hw : GowdyAdaptiveWeightRepair.w (x n) E+GowdyAdaptiveWeightRepair.w (x n+1) E ≤ 4*x n := by
    linarith [Real.log_le_sub_one_of_pos hx, Real.log_le_sub_one_of_pos (by positivity : 0<x n+1)]
  refine ⟨by unfold adaptiveHop; positivity, ?_⟩
  unfold adaptiveHop
  have hmul := mul_le_mul hb hw (by positivity : 0 ≤ GowdyAdaptiveWeightRepair.w (x n) E+GowdyAdaptiveWeightRepair.w (x n+1) E) hM.le
  linarith

#print axioms triadG_squared_bound
#print axioms original_hop_linear
#print axioms adaptive_hop_linear
end LQG.Phenomenology.GowdyOriginalHoppingRepair
