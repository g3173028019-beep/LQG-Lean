import LQG.Canonical.ChangingSpinCurrent
import LQG.Canonical.ChangingSpinGrowth
import Mathlib.Analysis.PSeries
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Finset Filter Topology
open scoped InnerProductSpace
theorem edge_flow_bound(u:H)(p:Word)(b:Bool):|flow u p b|≤((p.length:ℝ)+2)*(‖u p‖^2+‖u (b::p)‖^2):=by
  rw [flow,abs_mul]
  calc
    _ ≤ ((p.length:ℝ)+2)*‖star (u p)*u (b::p)‖:=mul_le_mul (hop_growth p b) (Complex.abs_im_le_norm _) (abs_nonneg _) (by positivity)
    _ ≤ _:=by rw [norm_mul,norm_star];apply mul_le_mul_of_nonneg_left _ (by positivity);nlinarith only [sq_nonneg (‖u p‖-‖u (b::p)‖),sq_nonneg ‖u p‖,sq_nonneg ‖u (b::p)‖]
def envelope(u:H)(n:ℕ):ℝ:=2*layerMass u n+layerMass u (n+1)
theorem envelope_summable(u:H):Summable (envelope u):=
  ((layerMass_summable u).mul_left 2).add ((summable_nat_add_iff 1).mpr (layerMass_summable u))
theorem outer_bound(u:H)(n:ℕ):|outerFlow u n|≤((n:ℝ)+2)*envelope u n:=by
  unfold outerFlow
  calc
    _ ≤ ∑p∈layer n,|flow u p false+flow u p true|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑p∈layer n,((n:ℝ)+2)*(2*‖u p‖^2+(‖u (false::p)‖^2+‖u (true::p)‖^2)):=by
      apply Finset.sum_le_sum;intro p hp
      have a:=edge_flow_bound u p false;have b:=edge_flow_bound u p true
      rw [(mem_layer p n).mp hp] at a b
      nlinarith only [a,b,abs_add_le (flow u p false) (flow u p true)]
    _ = _:=by rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←layer_sum (fun p=>‖u p‖^2) n];rfl
theorem small_current(u:H){ε:ℝ}(he:0<ε):∃ᶠ n in atTop,|outerFlow u n|<ε:=by
  by_contra! h
  have nh:¬Summable (fun n:ℕ=>1/((n:ℝ)+2)):=by
    intro s;apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff (f:=fun n:ℕ=>1/(n:ℝ)) 2).mp;simpa using s
  apply nh;apply Summable.of_norm_bounded_eventually_nat ((envelope_summable u).mul_left (1/ε))
  filter_upwards [h] with n hn
  have q:ε≤((n:ℝ)+2)*envelope u n:=hn.trans (outer_bound u n)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),one_div_mul_eq_div]
  apply (div_le_div_iff₀ (by positivity) he).mpr;nlinarith only [q]
theorem no_deficiency(g:ℝ){z:ℂ}(hz:z.im≠0)(u:H)(rows:∀p:Word,inner ℂ (column g p) u=z*u p):u=0:=by
  apply lp.ext;funext q;change u q=0;by_contra nq
  let ε := (abs z.im) * ‖u q‖^2
  have ep:0<ε:=mul_pos (abs_pos.mpr hz) (sq_pos_of_pos (norm_pos_iff.mpr nq))
  obtain ⟨n,low,late⟩:=((small_current u ep).and_eventually (eventually_ge_atTop q.length)).exists
  have a:‖u q‖^2≤layerMass u q.length:=Finset.single_le_sum (fun p _=>sq_nonneg ‖u p‖) ((mem_layer q _).mpr rfl)
  have b:layerMass u q.length ≤ ∑k∈range (n+1),layerMass u k:=Finset.single_le_sum (fun k _=>layerMass_nonneg u k) (Finset.mem_range.mpr (by omega))
  have non:0≤∑k∈range (n+1),layerMass u k:=Finset.sum_nonneg fun k _=>layerMass_nonneg u k
  have v:ε≤|outerFlow u n|:=by rw [←ball_flow g z u rows n,abs_mul,abs_of_nonneg non];exact mul_le_mul_of_nonneg_left (a.trans b) (abs_nonneg _)
  exact low.not_ge v
#print axioms outer_bound
#print axioms no_deficiency
end
end LQG.Canonical.ChangingSpinTree
