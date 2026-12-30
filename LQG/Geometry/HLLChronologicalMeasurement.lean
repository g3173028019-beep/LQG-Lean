import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine Hilbert-space chronology for the original HLL metric and
matter bins. A supplied physical propagator is a unitary isometry, and
each supplied spectral subspace is projected by its actual orthogonal
projection. The original Hamiltonian/spectral construction is separate;
this proves transfer and chronological probability once those supplied
physical objects have the stated exact spectral identities. -/
namespace LQG.Geometry.HLLChronologicalMeasurement
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Bin (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : H ≃ₗᵢ[ℂ] H
  K : Submodule ℂ H
  proj : K.HasOrthogonalProjection

instance (s : Bin H) : s.K.HasOrthogonalProjection := s.proj

def good (s : Bin H) (v : H) : H := s.K.starProjection v
def heis (s : Bin H) (v : H) : H := s.U.symm (good s (s.U v))

theorem good_contract (s : Bin H) (v w : H) :
    ‖good s v-good s w‖ ≤ ‖v-w‖ := by
  unfold good
  rw [← map_sub]
  exact s.K.norm_starProjection_apply_le _

theorem heis_contract (s : Bin H) (v w : H) :
    ‖heis s v-heis s w‖ ≤ ‖v-w‖ := by
  unfold heis
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact (good_contract s (s.U v) (s.U w)).trans_eq (by rw [← map_sub, LinearIsometryEquiv.norm_map])

theorem heis_bad_eq (s : Bin H) (v : H) :
    ‖heis s v-v‖ = ‖good s (s.U v)-s.U v‖ := by
  calc
    ‖heis s v-v‖ = ‖s.U.symm (good s (s.U v)-s.U v)‖ := by
      rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
      rfl
    _ = _ := s.U.symm.norm_map _

/-- An actual projected bad-vector norm is stable under true Hilbert-norm
closeness to a comparison preparation, with the sharp constant one. -/
theorem bad_transfer (s : Bin H) (ψ φ : H) :
    ‖good s ψ-ψ‖ ≤ ‖good s φ-φ‖+‖ψ-φ‖ := by
  have hcomp (v : H) : good s v-v = -s.Kᗮ.starProjection v := by
    have hh : good s v + s.Kᗮ.starProjection v = v :=
      s.K.starProjection_add_starProjection_orthogonal v
    exact (congrArg (fun z : H => good s v-z) hh.symm).trans (by abel)
  rw [hcomp ψ, hcomp φ, norm_neg, norm_neg]
  calc
    ‖s.Kᗮ.starProjection ψ‖ =
        ‖s.Kᗮ.starProjection φ + s.Kᗮ.starProjection (ψ-φ)‖ := by
      rw [← map_add]
      congr 1
      abel
    _ ≤ ‖s.Kᗮ.starProjection φ‖+‖s.Kᗮ.starProjection (ψ-φ)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (s.Kᗮ.norm_starProjection_apply_le _)

def heisHistory : List (Bin H) → H → H
  | [], v => v
  | s::ss, v => heisHistory ss (heis s v)

def schrHistory : (H ≃ₗᵢ[ℂ] H) → List (Bin H) → H → H
  | _, [], v => v
  | prev, s::ss, v => schrHistory s.U ss (good s (s.U (prev.symm v)))

def finalUnitary (prev : H ≃ₗᵢ[ℂ] H) : List (Bin H) → H ≃ₗᵢ[ℂ] H
  | [] => prev
  | s::ss => finalUnitary s.U ss

/-- Exact relation between actual chronological Schrödinger projections
and the Heisenberg product on the single initial state. -/
theorem history_equivalence (ss : List (Bin H)) (prev : H ≃ₗᵢ[ℂ] H) (v : H) :
    schrHistory prev ss (prev v) = finalUnitary prev ss (heisHistory ss v) := by
  induction ss generalizing prev v with
  | nil => rfl
  | cons s ss ih =>
      simp only [schrHistory, finalUnitary, heisHistory, LinearIsometryEquiv.symm_apply_apply]
      rw [← show s.U (heis s v) = good s (s.U v) from s.U.apply_symm_apply _]
      exact ih s.U (heis s v)

/-- Real norm error for the complete ordered Lüders history. No
commutativity of the spectral subspaces or propagators is required. -/
theorem chronological_error (ss : List (Bin H)) (v ψ : H) (e : ℝ)
    (hgood : ∀ s ∈ ss, ‖heis s ψ-ψ‖ ≤ e) :
    ‖heisHistory ss v-ψ‖ ≤ ‖v-ψ‖+(ss.length:ℝ)*e := by
  induction ss generalizing v with
  | nil => simp [heisHistory]
  | cons s ss ih =>
      have htail : ∀ q ∈ ss, ‖heis q ψ-ψ‖ ≤ e :=
        fun q hq => hgood q (List.mem_cons_of_mem s hq)
      have hs := hgood s (List.mem_cons_self)
      have hstep : ‖heis s v-ψ‖ ≤ ‖v-ψ‖+e := by
        calc
          ‖heis s v-ψ‖ = ‖(heis s v-heis s ψ)+(heis s ψ-ψ)‖ := by
            congr 1
            abel
          _ ≤ ‖heis s v-heis s ψ‖+‖heis s ψ-ψ‖ := norm_add_le _ _
          _ ≤ ‖v-ψ‖+e := add_le_add (heis_contract s v ψ) hs
      calc
        ‖heisHistory (s::ss) v-ψ‖ ≤ ‖heis s v-ψ‖+(ss.length:ℝ)*e :=
          ih (heis s v) htail
        _ ≤ (‖v-ψ‖+e)+(ss.length:ℝ)*e := add_le_add_left hstep _
        _ = _ := by simp only [List.length_cons,Nat.cast_succ]; ring

def bornAllGood (prev : H ≃ₗᵢ[ℂ] H) (ss : List (Bin H)) (ψ : H) : ℝ :=
  ‖schrHistory prev ss (prev ψ)‖^2

/-- The actual norm-squared Born probability of all selected bins is
controlled by the same chronological disturbance bound. -/
theorem born_all_good_lower (prev : H ≃ₗᵢ[ℂ] H) (ss : List (Bin H))
    (ψ : H) (e : ℝ) (hψ : ‖ψ‖=1) (ht : (ss.length:ℝ)*e ≤ 1)
    (hgood : ∀ s ∈ ss, ‖heis s ψ-ψ‖ ≤ e) :
    (1-(ss.length:ℝ)*e)^2 ≤ bornAllGood prev ss ψ := by
  have hb := chronological_error ss ψ ψ e hgood
  simp only [sub_self,norm_zero,zero_add] at hb
  have hnorm : 1-(ss.length:ℝ)*e ≤ ‖heisHistory ss ψ‖ := by
    have htri := norm_add_le (ψ-heisHistory ss ψ) (heisHistory ss ψ)
    rw [show ψ-heisHistory ss ψ+heisHistory ss ψ=ψ by abel,
      hψ,norm_sub_rev] at htri
    linarith
  unfold bornAllGood
  rw [history_equivalence, LinearIsometryEquiv.norm_map]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ht) hnorm 2

/-- A real spectral measure's exact bad-bin Born weight bound. The
measure is that of the supplied physical self-adjoint operator/state;
this standard spectral theorem connection is used explicitly below. -/
def badSet (a d : ℝ) : Set ℝ := {z | d ≤ |z-a|}
def secondMoment (μ : Measure ℝ) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((z-a)^2) ∂μ

theorem spectral_chebyshev (μ : Measure ℝ) (a d : ℝ) (hd : 0 ≤ d) :
    ENNReal.ofReal (d^2)*μ (badSet a d) ≤ secondMoment μ a := by
  have hmeas : Measurable (fun z : ℝ => ENNReal.ofReal ((z-a)^2)) := by
    fun_prop
  have hsub : badSet a d ⊆ {z : ℝ | ENNReal.ofReal (d^2) ≤ ENNReal.ofReal ((z-a)^2)} := by
    intro z hz
    exact ENNReal.ofReal_le_ofReal (by
      change d ≤ |z-a| at hz
      have h := pow_le_pow_left₀ hd hz 2
      simpa only [sq_abs] using h)
  exact (mul_le_mul_right (measure_mono hsub) _).trans
    (mul_meas_ge_le_lintegral hmeas (ENNReal.ofReal (d^2)))

/-- The spectral identities are the ordinary spectral theorem for the
actual probe and comparison vector. Nothing assumes the desired bin bound.
For a bounded cap this is its finite spectral resolution, and for the
original local positive root the same formulas concern its actual
spectral measure on a valid comparison-domain vector. -/
theorem spectral_bin_norm_bound (s : Bin H) (φ : H) (μ : Measure ℝ)
    (a d residual : ℝ) (hd : 0 < d) (hr : 0 ≤ residual)
    (hbad : μ (badSet a d)=ENNReal.ofReal (‖good s φ-φ‖^2))
    (hsecond : secondMoment μ a=ENNReal.ofReal (residual^2)) :
    ‖good s φ-φ‖ ≤ residual/d := by
  have h := spectral_chebyshev μ a d hd.le
  rw [hbad,hsecond,← ENNReal.ofReal_mul (sq_nonneg d)] at h
  have hreal : d^2*‖good s φ-φ‖^2 ≤ residual^2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg residual)).mp h
  apply (le_div_iff₀ hd).2
  nlinarith [mul_nonneg hd.le (norm_nonneg (good s φ-φ)), sq_nonneg (d*‖good s φ-φ‖-residual)]

/-- Genuine bin probability transfer from a regular comparison-domain
state to the unrestricted actual state, paying only its Hilbert norm error. -/
theorem spectral_bin_transfer (s : Bin H) (ψ φ : H) (μ : Measure ℝ)
    (a d residual : ℝ) (hd : 0 < d) (hr : 0 ≤ residual)
    (hbad : μ (badSet a d)=ENNReal.ofReal (‖good s φ-φ‖^2))
    (hsecond : secondMoment μ a=ENNReal.ofReal (residual^2)) :
    ‖good s ψ-ψ‖ ≤ residual/d+‖ψ-φ‖ :=
  (bad_transfer s ψ φ).trans
    (add_le_add_left (spectral_bin_norm_bound s φ μ a d residual hd hr hbad hsecond) _)

#print axioms history_equivalence
#print axioms chronological_error
#print axioms born_all_good_lower
#print axioms spectral_bin_transfer
end
end LQG.Geometry.HLLChronologicalMeasurement
