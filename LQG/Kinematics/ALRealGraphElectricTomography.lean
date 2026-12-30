import LQG.Kinematics.PhysicalSpinCasimir
import LQG.Kinematics.SpinNetworkHaar
/-! Pinned-Mathlib adapter. The actual Jx²+Jy²+Jz² in the
Lightlike.SU2 symmetric representation acts on magnetic matrix
coefficients, not on an unconnected abstract list of eigenvalues.
Source pending pinned dependency availability; no build receipt. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.ElectricMetric
open Finset MeasureTheory
open scoped Matrix
variable {E : Type*} [Fintype E] [DecidableEq E]
def eig (n:ℕ):ℂ := ((n:ℂ)/2)*((n:ℂ)/2+1)
def edgeAction (s:Label)(u:SU2):ℂ :=
 (SpinDiff.casimir s.twiceJ * D s.twiceJ u) s.src s.tgt
theorem actual_edge_action (s:Label)(u:SU2):edgeAction s u=eig s.twiceJ*coefficient s u:=by
 rw [edgeAction,SpinDiff.casimir_from_rotations,Matrix.smul_mul,Matrix.one_mul]
 rfl
def oneLeg (e:E)(s:E→Label)(U:E→SU2):ℂ :=
 edgeAction (s e) (U e)*(∏ k ∈ univ.erase e, coefficient (s k) (U k))
theorem oneLeg_realized (e:E)(s:E→Label)(U:E→SU2):
 oneLeg e s U=eig (s e).twiceJ*tensorCoefficient s U:=by
 rw [oneLeg,actual_edge_action,tensorCoefficient,←mul_prod_erase univ
  (fun k=>coefficient (s k) (U k)) (mem_univ e)]
 ring
def energy (a:E→ℂ)(n:E→ℕ):ℂ:=∑ e,a e*eig (n e)
def H (a:E→ℂ)(s:E→Label)(U:E→SU2):ℂ:=∑ e,a e*oneLeg e s U
theorem tensor_eigen (a:E→ℂ)(s:E→Label)(U:E→SU2):
 H a s U=energy a (fun e=>(s e).twiceJ)*tensorCoefficient s U:=by
 simp only [H,energy,oneLeg_realized,Finset.sum_mul,mul_assoc]
theorem contracted_eigen {V:Type*}[Fintype V](a:E→ℂ)(n:E→ℕ)
 (s:V→E→Label)(c:V→ℂ)(same:∀v e,(s v e).twiceJ=n e)(U:E→SU2):
 (∑ v,c v*H a (s v) U)=energy a n*(∑ v,c v*tensorCoefficient (s v) U):=by
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro v _
 rw [tensor_eigen,show (fun e=>(s v e).twiceJ)=n from funext (same v)]
 ring
theorem distinct_edge_orthogonal (s t:E→Label)(i:E)(h:(s i).twiceJ≠(t i).twiceJ):
 (∫ U,tensorCoefficient s U * star (tensorCoefficient t U) ∂graphHaar E)=0:=by
 have hh:s≠t:=by intro eq;exact h (congrArg (fun p:E→Label=>(p i).twiceJ) eq)
 rw [graph_schur,if_neg hh]
/-- No unknown matrix element in the low-spin stiffness readout:
4 and 8 are twice-spin magnitudes of real SU(2) labels. -/
theorem one_edge_shift (a:E→ℂ)(i:E):
 energy a (fun e=>if e=i then 8 else 4)-energy a (fun _=>4)=14*a i:=by
 unfold energy
 rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
 · simp [eig];ring
 · intro b _ hb;simp [hb]
 · simp
#print axioms actual_edge_action
#print axioms contracted_eigen
#print axioms distinct_edge_orthogonal
#print axioms one_edge_shift
end LQG.Kinematics.Graph.Spin.ElectricMetric
