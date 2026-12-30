import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic
/-! Full Hilbert-space Bessel bound, including mixed normal states.
A positive trace-class density is a countable sum of rank-one
families with summable squared vector norms. An infinite mutually
orthogonal orbit cannot carry a fixed positive diagonal probability.
Ordinary pinned Mathlib source, no new kernel receipt claimed. -/
noncomputable section
namespace LQG.Kinematics.RealNormalSpatial
open scoped ComplexConjugate
variable {H N I:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H]
 (u:I→H)(v:N→H)
def mass (i:I):ℝ:=∑' n, ‖inner ℂ (u i) (v n)‖^2
theorem normal_diagonal (hu:Orthonormal ℂ u)(trace:Summable (fun n=>‖v n‖^2)):
 Summable (mass u v):=by
 let b:N×I→ℝ:=fun z=>‖inner ℂ (u z.2) (v z.1)‖^2
 have pos:0≤b:=fun _=>sq_nonneg _
 have h:Summable b:=(summable_prod_of_nonneg pos).2
   ⟨fun n=>hu.inner_products_summable (v n),
     Summable.of_nonneg_of_le (fun n=>tsum_nonneg (fun i=>sq_nonneg _))
       (fun n=>hu.tsum_inner_products_le (v n)) trace⟩
 have sw:Summable (fun p:I×N=>b (p.2,p.1)):=(Equiv.prodComm I N).summable_iff.2 h
 exact ((summable_prod_of_nonneg (f:=fun p:I×N=>b (p.2,p.1)) (fun _=>sq_nonneg _)).1 sw).2
theorem normal_orbit_zero [Infinite I](hu:Orthonormal ℂ u)
 (trace:Summable (fun n=>‖v n‖^2)){c:ℝ}(equal:∀i,mass u v i=c):c=0:=by
 have h:Summable (fun _:I=>c):=(normal_diagonal u v hu trace).congr equal
 have pos:0≤c:=by
   have i:Nonempty I:=inferInstance
   let j:=Classical.choice i
   rw [←equal j]
   exact tsum_nonneg fun n=>sq_nonneg _
 by_contra e
 have t:0<c:=lt_of_le_of_ne pos (Ne.symm e)
 exact not_finite I (Finite.of_summable_const t h)
end LQG.Kinematics.RealNormalSpatial
