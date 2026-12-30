import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Han 2612.40411v1, Eq.(17), Appendix B Eqs.(41)–(43).
At a hypercubic vertex pin the +1 rapidity to zero as in §II. Derive the
SHARP finite-site quadratic gap, keeping the negative boost measure term.
Per Cartesian component; full rapidities sum three identical blocks. -/
noncomputable section
namespace LQG.Continuum.BoostSite

abbrev Triple := Fin 3 → ℝ
def sum3 (f : Triple) := f 0 + f 1 + f 2
def plane (a b c d : ℝ) := (a-c)^2 + (a-d)^2 + (b-c)^2 + (b-d)^2
/-- Four oriented direction pairs. (0,u) is the pair with one pinned incidence.
All six coordinate planes and all four corners in each are included. -/
def corners (u : ℝ) (p m : Triple) : ℝ :=
  sum3 (fun i => plane 0 u (p i) (m i)) +
  plane (p 0) (m 0) (p 1) (m 1) + plane (p 0) (m 0) (p 2) (m 2) +
  plane (p 1) (m 1) (p 2) (m 2)

def mass (u : ℝ) (p m : Triple) : ℝ := u^2+sum3 (fun i => (p i)^2+(m i)^2)
def avg (p m : Triple) : ℝ := (sum3 p+sum3 m)/6
def contrast (p m : Triple) : ℝ := sum3 (fun i => ((p i+m i)/2-avg p m)^2)
def oddSq (p m : Triple) : ℝ := sum3 (fun i => (p i-m i)^2)
def gap : ℝ := 4-Real.sqrt 10

theorem corner_split (u : ℝ) (p m : Triple) :
    corners u p m = 6*u^2-12*u*avg p m+12*(avg p m)^2+
        16*contrast p m+3*oddSq p m := by
  unfold corners plane contrast oddSq avg sum3
  ring
theorem mass_split (u : ℝ) (p m : Triple) :
    mass u p m = u^2 + 6*(avg p m)^2 + 2*contrast p m + oddSq p m/2 := by
  unfold mass contrast oddSq avg sum3
  ring

/-- Sum-of-squares certificate for the grounded eight-incidence graph. -/
theorem sharp_certificate (u : ℝ) (p m : Triple) :
    corners u p m-gap*mass u p m =
    (2+Real.sqrt 10)*(u-(Real.sqrt 10-2)*avg p m)^2 +
    (8+2*Real.sqrt 10)*contrast p m + (1+Real.sqrt 10/2)*oddSq p m := by
  rw [corner_split,mass_split]
  unfold gap
  have hh : (Real.sqrt 10)^2 = 10 := Real.sq_sqrt (by norm_num)
  linear_combination (2*avg p m*u-(Real.sqrt 10-2)*(avg p m)^2)*hh

theorem grounded_gap (u : ℝ) (p m : Triple) : gap*mass u p m ≤ corners u p m := by
  apply sub_nonneg.mp
  rw [sharp_certificate]
  have hc : 0 ≤ contrast p m := by unfold contrast sum3; positivity
  have ho : 0 ≤ oddSq p m := by unfold oddSq sum3; positivity
  positivity

theorem saturated : 0 < mass (Real.sqrt 10-2) (fun _ => 1) (fun _ => 1) ∧
    corners (Real.sqrt 10-2) (fun _ => 1) (fun _ => 1) =
      gap * mass (Real.sqrt 10-2) (fun _ => 1) (fun _ => 1) := by
  constructor
  · dsimp [mass,sum3]; positivity
  · apply sub_eq_zero.mp
    rw [sharp_certificate]
    norm_num [contrast,oddSq,avg,sum3]

/-- Finite stack expectation S = <sum(k+2)n_k>. The negative 1/3 is from the
hyperbolic rapidity measure, not a term in the unweighted graph. -/
def effectiveQ (g S u : ℝ) (p m : Triple) : ℝ :=
  ((1+g^2)*S/12)*corners u p m - mass u p m/3

theorem coercive_iff (g S : ℝ) (hS : 0 ≤ S) :
    (∀ u p m, 0 < mass u p m → 0 < effectiveQ g S u p m) ↔
      4 < (1+g^2)*S*gap := by
  constructor
  · intro h
    let u := Real.sqrt 10-2
    let one : Triple := fun _ => 1
    have hs : corners u one one = gap*mass u one one := saturated.2
    have hn : 0 < mass u one one := saturated.1
    have hq := h u one one hn
    unfold effectiveQ at hq
    rw [hs] at hq
    have hh : 0 < (((1+g^2)*S/12)*gap-1/3)*mass u one one := by linarith only [hq]
    have hcoef := (mul_pos_iff_of_pos_right hn).mp hh
    linarith
  · intro h u p m hn
    have hcoef : 0 < ((1+g^2)*S/12)*gap-1/3 := by linarith
    have hc := mul_nonneg (show 0 ≤ (1+g^2)*S/12 by positivity)
      (sub_nonneg.mpr (grounded_gap u p m))
    unfold effectiveQ
    linarith only [hc,mul_pos hcoef hn]

#print axioms sharp_certificate
#print axioms saturated
#print axioms coercive_iff
end LQG.Continuum.BoostSite
