import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic
/-! Genuine nonseparable Hilbert direct sum: bounded invariant
operators cannot bypass the finite-index obstruction by giving
each individual magnetic input an infinite square-summable tail.
The joint Hilbert–Schmidt column, not a single basis element that a
connected stabilizer might rotate, must be used. -/
noncomputable section
namespace LQG.Kinematics.KS.BoundedBlock
variable {I J:Type*} {H:I→Type*} [∀i,NormedAddCommGroup (H i)]
theorem square_summable (f:lp H 2):Summable (fun i=>‖f i‖^2: I→ℝ):=by
 have h:=f.memℓp.summable (by norm_num:0<(2:ENNReal).toReal)
 simpa using h
theorem magnetic_columns (cols:J→lp H 2)(slots:Finset J):
 Summable (fun i=>∑ j ∈ slots,‖cols j i‖^2: I→ℝ):=by
 classical
 induction slots using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih=>
   simp only [Finset.sum_insert ha]
   exact (square_summable (cols a)).add ih
theorem finite_constant_orbit (cols:J→lp H 2)(slots:Finset J)
 (orbit:Set I)(c:ℝ)(positive:0<c)
 (h:∀i∈orbit,∑ j ∈ slots,‖cols j i‖^2=c):orbit.Finite:=by
 have sub:Summable (fun i:orbit=>∑ j ∈ slots,‖cols j i.1‖^2):=
   (magnetic_columns cols slots).subtype (·∈orbit)
 have const:Summable (fun _:orbit=>c):=sub.congr (fun i=>h _ i.2)
 letI : Finite orbit := Finite.of_summable_const positive const
 exact Set.toFinite _
/-- Instantiate by an actual bounded operator on the full KS
kinematical Hilbert space and an actual finite magnetic basis at x. -/
theorem bounded_orbit [∀i,NormedSpace ℂ (H i)] [DecidableEq I]
 (O:lp H 2→L[ℂ]lp H 2)(x:I)(basis:J→H x)(slots:Finset J)
 (orbit:Set I)(c:ℝ)(positive:0<c)
 (h:∀i∈orbit,∑ j ∈ slots,‖(O (lp.single 2 x (basis j))) i‖^2=c):
 orbit.Finite:=finite_constant_orbit (fun j=>O (lp.single 2 x (basis j))) slots orbit c positive h
end LQG.Kinematics.KS.BoundedBlock
