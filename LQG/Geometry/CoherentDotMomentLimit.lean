import LQG.Geometry.CoherentDotSecondBound
import LQG.Geometry.CoherentMomentTransferLimit
import LQG.Geometry.CoherentSecondIntegralError

namespace LQG.Geometry.CoherentDotMomentLimit
noncomputable section
open Complex Filter
open scoped Topology
open LQG.Kinematics.Graph
open LQG.Geometry.CoherentDotCoefficients
open LQG.Geometry.CoherentDotFirstBound
open LQG.Geometry.CoherentDotSecondBound
open LQG.Geometry.CoherentObservableTransfer
open LQG.Geometry.CoherentMomentTransferLimit
open LQG.Geometry.CoherentPairTransitions (complement rest)
open LQG.Geometry.CoherentSecondIntegralError (T_cont O_cont pairCoeff_cont)
open LQG.Geometry.CoherentSaddlePhase (base)

theorem complement_cont (i j:Fin 4) : Continuous (fun g:SU2=>complement g i j) := by
  unfold complement;exact continuous_finsetProd _ (fun l _=>O_cont l)

theorem firstCoeff_cont (i j:Fin 4) : Continuous (fun g:SU2=>firstCoeff g i j) := by
  unfold firstCoeff firstTerm
  apply continuous_finsetSum
  intro a _
  exact ((T_cont i (ax a)).mul (T_cont j (ax a))).mul (complement_cont i j)

theorem secondCoeff_cont (n:ℕ) (i j:Fin 4) : Continuous (fun g:SU2=>secondCoeff n g i j) := by
  unfold secondCoeff secondTerm
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  exact ((pairCoeff_cont n i (ax a) (ax b)).mul (pairCoeff_cont n j (ax a) (ax b))).mul ((complement_cont i j).pow 2)

theorem first_exact (n:ℕ) (i j:Fin 4) (hij:i≠j) : reading (n+1) 2 (D (n+1) i j)=ratio n 1 (fun g=>firstCoeff g i j) := by
  apply normalized_insert (n:=n) (shift:=1) (d:=2) (by omega) _ (D_herm (n+1) i j hij) (D_closed (n+1) i j) _
  intro g
  have h:=insert_dot n g i j hij
  exact h.trans (by ring)

theorem second_exact (n:ℕ) (i j:Fin 4) (hij:i≠j) : reading (n+2) 4 (D (n+2) i j*D (n+2) i j)=ratio n 2 (fun g=>secondCoeff n g i j) := by
  refine normalized_insert (n:=n) (shift:=2) (d:=4) (by omega) _ ?_ ?_ (fun g=>secondCoeff n g i j) ?_
  · rw [Matrix.conjTranspose_mul,D_herm _ _ _ hij]
  · intro v hv
    rw [←Matrix.mulVec_mulVec]
    exact D_closed _ _ _ _ (D_closed _ _ _ _ hv)
  · intro g
    have h:=insert_dot_square n g i j hij
    exact h.trans (by ring)

theorem first_limit (i j:Fin 4) (hij:i≠j) : Tendsto (fun n:ℕ=>reading (n+1) 2 (D (n+1) i j)) atTop (𝓝 (classicalDot i j:ℂ)) := by
  simp_rw [first_exact _ i j hij]
  apply ratio_limit 1 (by norm_num) (fun _ g=>firstCoeff g i j) (fun _=>firstCoeff_cont i j) (classicalDot i j:ℂ) (C:=0) (D:=3072) (by norm_num) (by norm_num)
  intro n g
  simpa only [zero_div,zero_add,pow_one,firstDelta] using first_delta_bound g i j hij

theorem second_limit (i j:Fin 4) (hij:i≠j) : Tendsto (fun n:ℕ=>reading (n+2) 4 (D (n+2) i j*D (n+2) i j)) atTop (𝓝 ((classicalDot i j:ℂ)^2)) := by
  simp_rw [second_exact _ i j hij]
  apply ratio_limit 2 (by norm_num) (fun n g=>secondCoeff n g i j) (fun n=>secondCoeff_cont n i j) ((classicalDot i j:ℂ)^2) exchangeConstant_nonneg mainConstant_nonneg
  intro n g
  exact second_delta_bound n g i j hij

#print axioms first_exact
#print axioms first_limit
#print axioms second_limit
end
end LQG.Geometry.CoherentDotMomentLimit
