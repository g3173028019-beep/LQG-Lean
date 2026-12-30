import LQG.Continuum.ShapeLocalEntropyCountermodel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
/-! Counts the actual constrained field space of the four-direction
local sharpness example; the vanishing ratio is a genuine partition
ratio, not a toy sequence prescribed independently on different
rectangles. This model is NOT Han's SL2 spin foam. -/
noncomputable section
open Filter Real
open scoped Topology
namespace LQG.Continuum.ShapeLineModel
def lineEquiv (X:Type)(n:ℕ):Along X n ≃ (X→Bool) where
 toFun:=lineSeed;invFun:=inflate
 left_inv:=recover;right_inv:=evaluate_inflated
noncomputable instance {X:Type}[Fintype X]{n:ℕ}:Fintype (Along X n):=
 Fintype.ofEquiv (X→Bool) (lineEquiv X n).symm
theorem line_card (X:Type)[Fintype X](n:ℕ):Fintype.card (Along X n)=2^Fintype.card X:=by
 rw [Fintype.card_congr (lineEquiv X n)];simp
def fieldEquiv (a b c d:ℕ):Field a b c d ≃
 Along (Trans (b+1) (c+1) (d+1)) a × Along (Trans (a+1) (c+1) (d+1)) b ×
 Along (Trans (a+1) (b+1) (d+1)) c × Along (Trans (a+1) (b+1) (c+1)) d where
 toFun f:=(f.axis0,f.axis1,f.axis2,f.axis3)
 invFun v:=⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
noncomputable instance (a b c d:ℕ):Fintype (Field a b c d):=
 Fintype.ofEquiv _ (fieldEquiv a b c d).symm
theorem true_partition_card (a b c d:ℕ):Fintype.card (Field a b c d)=count (a+1) (b+1) (c+1) (d+1):=by
 rw [Fintype.card_congr (fieldEquiv a b c d)]
 simp only [Fintype.card_prod,line_card,Trans,Fintype.card_fin,count,surface,←pow_add]
 congr 1 <;> ring
theorem normalized_double_cube (n:ℕ):
 (count (2*n) (2*n) (2*n) (2*n):ℝ)/(count n n n n:ℝ)^16=(1/2:ℝ)^(32*n^3):=by
 have c:((count n n n n:ℕ):ℝ)^16=(count (2*n) (2*n) (2*n) (2*n):ℝ)*2^(32*n^3):=by exact_mod_cast double_cube n
 have nz:(count (2*n) (2*n) (2*n) (2*n):ℝ)≠0:=by unfold count;positivity
 rw [c,←div_div,div_self nz,one_div,one_div,inv_pow]
theorem collapse_in_local_theory:
 Tendsto (fun n:ℕ=>(count (2*n) (2*n) (2*n) (2*n):ℝ)/(count n n n n:ℝ)^16) atTop (𝓝 0):=by
 simp_rw [normalized_double_cube]
 have grow:Tendsto (fun n:ℕ=>32*n^3) atTop atTop:=by
   apply tendsto_atTop.2;intro b
   filter_upwards [eventually_ge_atTop (max 1 b)] with n hn
   have g:1≤n:= (le_max_left ..).trans hn
   have l:b≤n:= (le_max_right ..).trans hn
   have u:n≤n^3:=by
     calc n=n*1*1:=by ring
          _≤n*n*n:=by gcongr
          _=n^3:=by ring
   omega
 exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).comp grow
#print axioms true_partition_card
#print axioms collapse_in_local_theory
end LQG.Continuum.ShapeLineModel
