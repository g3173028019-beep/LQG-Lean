import LQG.Canonical.VarParentGraph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Actual global smooth representatives in the chosen chart: the lapse
density components N,M and the scalar habitat label equal the prescribed
germs at the center, with zero lapse and unit test profile on all spectators.
A lapse is here a component in the chosen local nonzero density frame. -/
namespace LQG.Canonical.VarTetra.Parent
noncomputable section
open Matrix Filter Topology LQG.Geometry.FluxTetrahedron
open scoped ContDiff
def radiusSq (p:V):ℝ:=p ⬝ᵥ p
def cut (p:V):ℝ:=Real.smoothTransition (2-4*radiusSq p)
def test (p:V):ℝ:=1+cut p*p 0
def lapse (p:V):ℝ:=cut p*p 0
theorem radius_smooth: ContDiff ℝ ∞ radiusSq:=by unfold radiusSq dotProduct;fun_prop
theorem smooth_cut:ContDiff ℝ ∞ cut:=by
  apply Real.smoothTransition.contDiff.comp
  exact contDiff_const.sub (contDiff_const.mul radius_smooth)
theorem smooth_labels:ContDiff ℝ ∞ test ∧ ContDiff ℝ ∞ lapse:=by
  exact ⟨contDiff_const.add (smooth_cut.mul (contDiff_apply ℝ (fun _:Fin 3=>ℝ) (0:Fin 3))),smooth_cut.mul (contDiff_apply ℝ (fun _:Fin 3=>ℝ) (0:Fin 3))⟩
theorem at_center {p:V} (h:radiusSq p≤1/4):cut p=1 ∧ lapse p=p 0 ∧ test p=1+p 0:=by
  have hc:cut p=1:=Real.smoothTransition.one_of_one_le (by linarith)
  simp [test,lapse,hc]
theorem at_corners {p:V} (h:1/2≤radiusSq p):cut p=0 ∧ lapse p=0 ∧ test p=1:=by
  have hc:cut p=0:=Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [test,lapse,hc]
theorem spectator_germ (i:E): ∀ᶠ p in 𝓝 (edge i),cut p=0 ∧ lapse p=0 ∧ test p=1:=by
  have h:(1/2:ℝ)<radiusSq (edge i):=by norm_num [radiusSq,inner]
  filter_upwards [continuousAt_const.eventually_lt radius_smooth.continuous.continuousAt h] with p hp
  exact at_corners hp.le
theorem marked_germ:∀ᶠ p in 𝓝 (0:V),cut p=1 ∧ lapse p=p 0 ∧ test p=1+p 0:=by
  have h:radiusSq 0<(1/4:ℝ):=by norm_num [radiusSq]
  filter_upwards [radius_smooth.continuous.continuousAt.eventually_lt continuousAt_const h] with p hp
  exact at_center hp.le

#print axioms smooth_labels
#print axioms spectator_germ
#print axioms marked_germ
end
end LQG.Canonical.VarTetra.Parent
