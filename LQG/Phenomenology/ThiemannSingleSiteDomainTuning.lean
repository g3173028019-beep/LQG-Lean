import Std
/-! Exact single-site mLQC-I wall cancellation and mean-volume threshold.
The lowest bound order κ is retained, rather than held fixed at its
horizontal/vertical specializations. The actual GR singularity then
makes 2κ the cutoff on the tuned branch (proved analytically in the note).
This kernel leaf checks the single-site all-parameter criterion following
from that continuation, including the strict inequality at γ²=3. -/
namespace LQG.Phenomenology.TRSingleSiteDomainTuning
open Std Lean.Grind
variable {R:Type} [Field R]

theorem geometric_tower_numerator (k u:R):
    k*(1-u)+2*u=k+(2-k)*u:=by grind

/-- At a de Sitter wall u=−x and x=(d−1)/(d+1), d=√(1+γ²).
The zero is precisely d(1−κ)=1 and cannot be an unremoved normalization. -/
theorem tuned_wall {x k d:R}(defx:x*(d+1)=d-1)(valid:d+1≠0)(two:(2:R)≠0):
    k-(2-k)*x=0 ↔ d*(1-k)=1:=by
  have H:(k-(2-k)*x)*(d+1)=2*(d*k-d+1):=by grind
  constructor
  · intro zero
    have hd:2*(d*k-d+1)=0:=by grind
    have inv:=Field.mul_inv_cancel two;grind
  · intro eq
    have i:=Field.mul_inv_cancel valid;grind

section
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem positive_factor {u p:R}(hp:0<p):0<u*p ↔ 0<u:=by
  constructor
  · intro a
    by_cases good:0<u
    · exact good
    · have b:u≤0:=by grind
      have h:=OrderedRing.mul_le_mul_of_nonneg_right b (le_of_lt hp)
      grind
  · exact fun h=>OrderedRing.mul_pos h hp

theorem mean_threshold {κ d γ:R}(hd:0<d)(D:d*d=1+γ*γ)(tuning:d*(1-κ)=1):
    1<2*κ ↔ 3<γ*γ :=by
  have p:0<d+2:=by grind
  have h:(2*κ-1)*d=d-2:=by grind
  have e:(d-2)*(d+2)=γ*γ-3:=by grind
  calc 1<2*κ ↔ 0<2*κ-1 :=by grind
       _ ↔ 0<(2*κ-1)*d := (positive_factor hd).symm
       _ ↔ 0<d-2 := by rw [h]
       _ ↔ 0<(d-2)*(d+2) := (positive_factor p).symm
       _ ↔ 3<γ*γ := by rw [e];grind

theorem boundary_is_logarithmic_case {κ d γ:R}(hd:0<d)(D:d*d=1+γ*γ)
    (tuning:d*(1-κ)=1):2*κ=1 ↔ γ*γ=3:=by
  have plus:d+2≠0:=by grind
  have inv:=Field.mul_inv_cancel plus
  have pos:d≠0:=by grind
  have j:=Field.mul_inv_cancel pos
  have h:(2*κ-1)*d=d-2:=by grind
  have e:(d-2)*(d+2)=γ*γ-3:=by grind
  constructor <;> intro v <;> grind

end
end LQG.Phenomenology.TRSingleSiteDomainTuning
#print axioms LQG.Phenomenology.TRSingleSiteDomainTuning.tuned_wall
#print axioms LQG.Phenomenology.TRSingleSiteDomainTuning.mean_threshold
#print axioms LQG.Phenomenology.TRSingleSiteDomainTuning.boundary_is_logarithmic_case
