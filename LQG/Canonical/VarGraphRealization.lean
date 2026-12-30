import LQG.Canonical.VarGenuineKinks
import LQG.Canonical.VarSingle

/-! Assemble the three bending curves in the order used in the measured
kink factor. The four tangent data used by the inner regulator are
available on *actual straight intervals* of the first graph at every
fixed ε, not merely formal tangent directions of imagined edges. -/
namespace LQG.Canonical.VarTetra.Arms
noncomputable section
open Matrix Finset Filter Topology LQG.Geometry.FluxTetrahedron
def position (e:ℝ):Fin 3→ℝ:=![radius*e^2,e^2,e^8]
def arc (r:ℕ) (e:ℝ) (i:E) (σ:Orders) (j:Fin 3):ℝ→V:=
  curve r e (position e j) i (arm i σ j)
theorem away (i:E) (σ:Orders) (j:Fin 3):i≠arm i σ j:=by
  have h:∀i:E,∀j:Fin 3,i≠other i j:=by decide
  exact h _ _
theorem positive_position {e:ℝ} (he:0<e) (j:Fin 3):0<position e j:=by
  have hr:=radius_bounds.1
  fin_cases j <;> simp [position] <;> positivity
theorem exact_arcs (r:ℕ) {e:ℝ} (he:0<e) (i:E) (σ:Orders) (j:Fin 3):
    arc r e i σ j 0=e •edge i ∧ arc r e i σ j 1=position e j •edge (arm i σ j) ∧
    Function.Injective (arc r e i σ j) ∧
    HasDerivAt (arc r e i σ j) ((e*coneScale e) •child e i (arm i σ j)) 0 ∧
    ¬∃s:ℝ,HasDerivAt (arc r e i σ j) (s •edge (arm i σ j)) 1:=by
  have H:=ends r e (position e j) i (arm i σ j)
  exact ⟨H.1,H.2,no_self_cross (away i σ j) r he (positive_position he _),first_tangent (away i σ j) r e (position e j),
    transverse_reattachment he _ (away i σ j)⟩
theorem different_arms {r:ℕ} {e:ℝ} (he:0<e) (i:E) (σ:Orders) {j k:Fin 3} (hd:j≠k)
    {t:ℝ} (ht:0<t) (hT:t≤1) (s:ℝ):arc r e i σ j t≠arc r e i σ k s:=
  arms_disjoint (away i σ j) (away i σ k) (diffArm i σ hd) r he (positive_position he _) ht hT s

theorem actual_straight {r:ℕ} {e:ℝ} (he:0<e) (i:E) (σ:Orders) (j:Fin 3) {s:ℝ}
    (hs:0 ≤ s) (small:s ≤ e/2):
    ∃t∈Set.Icc (0:ℝ) (1/2),arc r e i σ j t=e •edge i+s •child e i (arm i σ j):=by
  have u:1≤coneScale e:=by have h:=cone_sq e;have:=cone_pos e;nlinarith [sq_nonneg (e^2)]
  have h:=mul_pos he (cone_pos e)
  have ht:s/(e*coneScale e)≤1/2:=by
    apply (div_le_iff₀ h).2
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr u)]
  refine ⟨s/(e*coneScale e),⟨div_nonneg hs h.le,ht⟩,?_⟩
  rw [arc,stub (away i σ j) _ _ _ _ ht,div_mul_cancel₀ _ h.ne']
theorem nested_lengths {e d:ℝ} (hd:0<d) (small:d<1/2) (sep:d≤e/2):
    ∀s∈({d,2*d^2,d^2,d^8}:Finset ℝ),0 ≤ s ∧ s ≤ e/2:=by
  have pw (n:ℕ):d^(n+1)≤d:=by
    rw [pow_succ]
    have hn:d^n≤1:=pow_le_one₀ hd.le (by linarith)
    simpa using mul_le_mul_of_nonneg_right hn hd.le
  intro s h;simp only [mem_insert,mem_singleton] at h
  rcases h with h|h|h|h
  · subst s; exact ⟨hd.le,sep⟩
  · subst s; exact ⟨by positivity,by nlinarith [mul_nonneg hd.le (show 0≤1-2*d by linarith)]⟩
  · subst s; exact ⟨by positivity,(pw 1).trans sep⟩
  · subst s; exact ⟨by positivity,(pw 7).trans sep⟩
#print axioms exact_arcs
#print axioms different_arms
#print axioms actual_straight
#print axioms nested_lengths
end
end LQG.Canonical.VarTetra.Arms
