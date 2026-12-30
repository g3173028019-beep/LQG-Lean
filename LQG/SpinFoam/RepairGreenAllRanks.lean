import LQG.SpinFoam.RepairGreenRadialCarrier
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Set Real
noncomputable section

lemma green_scalar_bound (γ:ℝ)(n:ℕ){R:ℝ}(hR:0<R):
    greenNumerator γ n R≤((n:ℝ)+1)*R*exp (-R) := by
  have hN:magneticHS γ (R/2) n^2≤magneticTraceNorm γ (R/2) n:=
    magneticHS_sq_le_trace γ _ _
  have hS:=magneticTraceNorm_le_scalar γ (show 0<R/2 by positivity) n
  have hs:0<sinh R:=sinh_pos_iff.mpr hR
  unfold greenNumerator
  calc
    _≤exp (-R)*sinh R*(((n:ℝ)+1)*phiRadial (2*(R/2))) :=
      mul_le_mul_of_nonneg_left (hN.trans hS) (mul_nonneg (exp_pos _).le hs.le)
    _=_:=by rw [show 2*(R/2)=R by ring];unfold phiRadial;field_simp <;> ring

/-- All magnetic ranks, including n=0 and n=1, in the actual minimal
K Green numerator. The larger-rank bound was proved previously by
the nuclear/HS crossover, and the remaining two true scalar cases
use the unitary spherical envelope. -/
theorem actual_green_all_ranks (γ:ℝ)(n:ℕ):
    IntegrableOn (greenNumerator γ n) (Ioi 0) ∧
    (∫ R in Ioi (0:ℝ),greenNumerator γ n R)≤33+16*log ((n:ℝ)+1) := by
  by_cases hn:2≤n
  · exact actual_green_radial_bound γ hn
  · have hn2:((n:ℝ)+1)≤2 := by exact_mod_cast (show n+1≤2 by omega)
    have hb(R:ℝ)(hR:0<R):greenNumerator γ n R≤4*exp ((-1/2:ℝ)*R):=by
      have he:R≤2*exp (R/2):=by linarith [Real.add_one_le_exp (R/2)]
      calc
        _≤((n:ℝ)+1)*R*exp (-R):=green_scalar_bound γ n hR
        _≤2*(2*exp (R/2))*exp (-R):=
          mul_le_mul_of_nonneg_right (mul_le_mul hn2 he hR.le (by norm_num)) (exp_pos _).le
        _=4*exp ((-1/2:ℝ)*R):=by
          rw [show 2*(2*exp (R/2))*exp (-R)=4*(exp (R/2)*exp (-R)) by ring,←exp_add]
          congr 1
          ring
    have hi:IntegrableOn (fun R:ℝ=>4*exp ((-1/2:ℝ)*R)) (Ioi 0):=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0).const_mul _
    have hI:IntegrableOn (greenNumerator γ n) (Ioi 0):=by
      apply hi.mono' (green_measurable γ n).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with R hR
      rw [norm_of_nonneg (green_nonneg γ n hR)]
      exact hb R hR
    refine ⟨hI,?_⟩
    have hC:(∫ R in Ioi (0:ℝ),4*exp ((-1/2:ℝ)*R))=8:=by
      rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0)]
      norm_num
    calc
      (∫R in Ioi (0:ℝ),greenNumerator γ n R) ≤
        (∫R in Ioi (0:ℝ),4*exp ((-1/2:ℝ)*R)) :=
          setIntegral_mono_on hI hi measurableSet_Ioi hb
      _ = 8 := hC
      _ ≤ 33+16*log ((n:ℝ)+1) := by
        have hlog:0≤log ((n:ℝ)+1):=log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
        linarith

def greenMinimalScalar (γ:ℝ)(n:ℕ):ℝ:=
  (∫R in Ioi (0:ℝ),greenNumerator γ n R)/((n:ℝ)+1)

theorem green_minimal_bound (γ:ℝ)(n:ℕ):greenMinimalScalar γ n≤
    (33+16*log ((n:ℝ)+1))/((n:ℝ)+1):=
  div_le_div_of_nonneg_right (actual_green_all_ranks γ n).2 (by positivity)

#print axioms actual_green_all_ranks
#print axioms green_minimal_bound
end
end LQG.SpinFoam.Magnetic
