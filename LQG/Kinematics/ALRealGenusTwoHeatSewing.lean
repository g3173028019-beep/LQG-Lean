import LQG.Continuum.HandleTopology
import LQG.Kinematics.ALRealTorusHeatHandle
/-! Sew TWO independent Haar torus handles at one shared, unfixed
holonomy. Each right-hand side is still a function on the first handle,
not a second copy of the torus partition. Coefficients may include a
central source sign. Infinite heat convergence is a separate estimate. -/
noncomputable section
namespace LQG.Kinematics.Graph.GenusTwo
open MeasureTheory Spin
open LQG.Continuum.MatrixClass (handleWord handle_matrix)
open scoped Matrix
def otherHandle (n:ℕ)(C:SU2):ℂ:=
 (Spin.mean (m:=n) (n:=n) (fun h:SU2=>Spin.mean (m:=n) (n:=n)
  (fun g:SU2=>Spin.D n (C*handleWord g h)))).trace
theorem otherHandle_multiplier (n:ℕ)(C:SU2):
 otherHandle n C=((n+1:ℂ)⁻¹^2)*character n C:=by
 rw [otherHandle,handle_matrix,Matrix.trace_smul];rfl
def filtered (a:ℕ→ℂ)(N:ℕ)(C:SU2):ℂ:=
 ∑n∈Finset.range N,(n+1:ℂ)*a n*otherHandle n C
theorem filtered_central (a:ℕ→ℂ)(N:ℕ)(C:SU2):
 filtered a N C=∑n∈Finset.range N,(a n/(n+1:ℂ))*character n C:=by
 unfold filtered;apply Finset.sum_congr rfl;intro n _
 rw [otherHandle_multiplier]
 field_simp [show (n+1:ℂ)≠0 by exact_mod_cast Nat.succ_ne_zero n]
theorem filtered_on_true_handle (a:ℕ→ℂ)(N:ℕ)(g h:SU2):
 filtered a N (TorusFlat.W g h)=
 TorusFlat.cutoff (fun n=>a n/(n+1:ℂ)^2) N (TorusFlat.W g h):=by
 rw [filtered_central];unfold TorusFlat.cutoff
 apply Finset.sum_congr rfl;intro n _
 field_simp [show (n+1:ℂ)≠0 by exact_mod_cast Nat.succ_ne_zero n]
theorem partition (a:ℕ→ℂ)(N:ℕ):
 (∫h:SU2,(∫g:SU2,filtered a N (TorusFlat.W g h) ∂H) ∂H)=
 ∑n∈Finset.range N,a n/(n+1:ℂ)^2:=by
 simp_rw [filtered_on_true_handle];exact TorusFlat.both_cutoff _ _
#print axioms filtered_central
#print axioms partition
end LQG.Kinematics.Graph.GenusTwo
