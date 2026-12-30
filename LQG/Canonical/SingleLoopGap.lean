import LQG.Canonical.SingleLoopCompactLevel
import LQG.Canonical.SingleLoopZeroKernel
import Mathlib.Topology.Semicontinuity.Basic
/-! A strictly positive attained variational gap on the full
nondegenerate one-loop Hilbert sector for any real Immirzi parameter.
The energy is the squared positive symmetrization of the FULL raw
vertex (not the imaginary Euclidean part). Compare the decoupled
spin-zero vacuum. No statement about a gap across all LQG graphs. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
open Filter Topology Finset Set Metric LQG.Kinematics
def unitLevel(β E:ℝ):Set K:=level β 1 E ∩ {x|‖x‖=1}
theorem unit_compact(β E:ℝ):IsCompact (unitLevel β E):=
  (compact_level β 1 E).inter_right (isClosed_eq continuous_norm continuous_const)
theorem energy_dom {β M E:ℝ}{x:K}(h:x∈level β M E)(d:ℝ):
    energy β (wave x)≤d ↔ x∈level β M d:=by
  have hs:=(level_spec h).1
  constructor
  · intro e;refine ⟨h.1,fun N=>?_⟩
    exact (hs.sum_le_tsum (range N) (fun i _=>show 0≤q β (wave x) i by unfold q;positivity)).trans e
  · intro h';exact (level_spec h').2
theorem well_pos (β:ℝ)(x:K)(hx:‖x‖=1)(hs:Summable (q β (wave x))):0<energy β (wave x):=by
  have hpos:∀n,0≤q β (wave x) n:=fun n=>by unfold q;positivity
  by_contra! e
  have z:∀n,imagPart (wave x) n=0:=by
    intro n
    have v: q β (wave x) n≤energy β (wave x):=hs.le_tsum n (fun i _=>hpos i)
    unfold q at v
    have nz:‖imagPart (wave x) n‖=0:=by nlinarith only [v,e,sq_nonneg ‖R β (wave x) n‖,norm_nonneg (imagPart (wave x) n)]
    exact norm_eq_zero.mp nz
  have tx:=no_zero_on_Haar x z
  rw [tx,norm_zero] at hx;norm_num at hx
theorem ground_state(β:ℝ):
    ∃g:K,‖g‖=1 ∧ Summable (q β (wave g)) ∧ 0<energy β (wave g) ∧
        ∀x:K,‖x‖=1→Summable (q β (wave x))→energy β (wave g)≤energy β (wave x):=by
  let s:K:=b 0
  have n:‖s‖=1:=b.orthonormal.norm_eq_one 0
  have hs:Summable (q β (wave s)):=(actual_domain β s).mpr (Diagonal.mode_mem b L 0)
  let E:=energy β (wave s)
  have level_of {x:K} (hn:‖x‖=1)(hq:Summable (q β (wave x)))(he:energy β (wave x)≤E):
      x∈unitLevel β E:=by
    exact ⟨⟨hn.le,fun N=>(hq.sum_le_tsum (range N)
      (fun i _=>show 0≤q β (wave x) i by unfold q;positivity)).trans he⟩,hn⟩
  have ss:s∈unitLevel β E:=level_of n hs le_rfl
  have sem:LowerSemicontinuousOn (fun x:K=>energy β (wave x)) (unitLevel β E):=by
    apply lowerSemicontinuousOn_iff_preimage_Iic.mpr
    intro d;refine ⟨level β 1 d,level_closed β 1 d,?_⟩
    ext x;constructor
    · intro ⟨hx,he⟩;exact ⟨hx,(energy_dom hx.1 d).mp he⟩
    · intro ⟨hx,he⟩;exact ⟨hx,(energy_dom hx.1 d).mpr he⟩
  obtain ⟨g,hg,min⟩:=sem.exists_isMinOn ⟨s,ss⟩ (unit_compact β E)
  have hgq:=(level_spec hg.1).1
  refine ⟨g,hg.2,hgq,well_pos β g hg.2 hgq,?_⟩
  intro x hn hq;by_cases e:energy β (wave x)≤E
  · exact isMinOn_iff.mp min _ (level_of hn hq e)
  · exact (level_spec hg.1).2.trans (le_of_not_ge e)
#print axioms well_pos
#print axioms ground_state
end
end LQG.Canonical.SingleLoop.FullForm
