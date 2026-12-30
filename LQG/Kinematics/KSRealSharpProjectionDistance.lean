import LQG.Kinematics.KSFiniteSharpSupportEscape
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic
/-! Actual possibly nonseparable Hilbert direct sum. Along labels
approaching b in the smooth topology, the diagonal of a fixed
bounded KS norm-observable has a norm-continuous spin-vector value.
The universal projection onto b is uniformly at least 1/2 away. -/
noncomputable section
namespace LQG.Kinematics.KS.WeylWord.RealHilbert
open Filter Topology
variable {I H:Type*}[DecidableEq I][NormedAddCommGroup H][NormedSpace ℂ H]
abbrev F (I H:Type*)[NormedAddCommGroup H]:=lp (fun _:I=>H) 2
abbrev Op (I H:Type*)[NormedAddCommGroup H][NormedSpace ℂ H]:=F I H→L[ℂ]F I H
def ket (b:I)(u:H):F I H:=lp.single 2 b u
def sector (b:I):Op I H:=
 (lp.singleContinuousLinearMap ℂ (fun _:I=>H) 2 b).comp (lp.evalCLM ℂ (fun _:I=>H) 2 b)
def response (A:Op I H)(b:I)(u:H):H:=(A (ket b u)) b
theorem response_bound (A:Op I H)(b:I)(u:H):‖response A b u‖≤‖A‖*‖u‖:=by
 calc
  _ ≤ ‖A (ket b u)‖:=lp.norm_apply_le_norm (by norm_num) _ _
  _ ≤ ‖A‖*‖ket b u‖:=A.le_opNorm _
  _ = _:=by dsimp [ket];rw [lp.norm_single (by norm_num)]
theorem response_same (b:I)(u:H):response (sector b) b u=u:=by
 change lp.single 2 b (lp.single 2 b u b) b=_
 simp only [lp.single_apply_self]
theorem response_different {b j:I}(h:j≠b)(u:H):response (sector b) j u=0:=by
 change lp.single 2 b (lp.single 2 j u b) j=_
 exact lp.single_apply_ne 2 b _ h
theorem uniform_lower (b:I)(j:ℕ→I)(away:∀n,j n≠b)(A:Op I H)(u:H)(un:‖u‖=1)
 (continuity:Tendsto (fun n=>response A (j n) u) atTop (𝓝 (response A b u))):
 1/2≤‖A-sector b‖:=by
 have lin (p:I):response (A-sector b) p u=response A p u-response (sector b) p u:=rfl
 have hb:=response_bound (A-sector b) b u
 rw [lin,response_same,un,mul_one] at hb
 have bound (n:ℕ):‖response A (j n) u‖≤‖A-sector b‖:=by
  have h:=response_bound (A-sector b) (j n) u
  rwa [lin,response_different (away n),sub_zero,un,mul_one] at h
 have h0:=le_of_tendsto_of_tendsto' continuity.norm (tendsto_const_nhds (x:=‖A-sector b‖)) bound
 have tri:‖u‖≤‖response A b u‖+‖u-response A b u‖:=by
  simpa using norm_add_le (response A b u) (u-response A b u)
 rw [un,norm_sub_rev u (response A b u)] at tri;linarith
#print axioms uniform_lower
end LQG.Kinematics.KS.WeylWord.RealHilbert
