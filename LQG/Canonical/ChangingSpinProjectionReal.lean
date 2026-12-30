import LQG.Canonical.ChangingSpinFormCoreIdent
import LQG.Canonical.ChangingSpinNegativeIndex
import LQG.Canonical.ChangingSpinProjectionGap
import Mathlib.Topology.Order.Monotone
/-! Standard real Hilbert-space specialization. The core results are
already kernel-checked; this Mathlib-dependent glue is SOURCE ONLY
until the pinned imports can be checked. Positivity is a closed upper ray
in the PHYSICAL Lorentzian coupling, not another synonym of semiboundedness. -/
namespace LQG.Canonical.ChangingSpinTree.FormRealization
noncomputable section
open Set ConePencil ConeHP SpinForm HilbertCavity RiccatiTrial PositiveEnvelope
open scoped InnerProductSpace
def positiveParameters:Set ℝ:={g | ∀n (f:V n→ℝ), 0≤eng roots g n 0 f}
def projectionThreshold:ℝ:=sInf positiveParameters
private theorem hi_eq:J.f gHi=(41/20:ℝ):=by norm_num [J,gHi]
private theorem lo_eq:J.f gRat=(203/100:ℝ):=by norm_num [J,gRat]
theorem upper_member:(41/20:ℝ)∈positiveParameters:=by
  intro n f
  have p:=positive_form roots (41/20:ℝ) (by rw [hi_eq]) n 0 f
  exact (mul_nonneg (inverseCharge_spec J 0).1.le (sq_nonneg _)).trans p
theorem strict_nonmember(g:ℝ)(h:g≤203/100):g∉positiveParameters:=by
  intro pos
  exact (actual_negative roots g (lo_eq.symm ▸ h)).not_ge (pos 29 (bareBlock roots))
theorem closed_parameters:IsClosed positiveParameters:=by
  have setEq:positiveParameters=⋂n:ℕ,⋂f:V n→ℝ,{g:ℝ | 0≤eng roots g n 0 f}:=by
    ext g;simp [positiveParameters]
  rw [setEq]
  exact isClosed_iInter fun n=>isClosed_iInter fun f=>isClosed_le continuous_const
    ((continuous_id.mul continuous_const).add continuous_const)
theorem parameters_up {g h:ℝ}(p:g∈positiveParameters)(gh:g≤h):h∈positiveParameters:=by
  intro n f;have lo:=p n f;have w:=W_nonnegative roots n 0 f
  have delta:=mul_le_mul_of_nonneg_right gh w
  change 0≤h*weighted nextT (onSite roots) n 0 f+hopping nextT (signed roots) n 0 f
  exact lo.trans (add_le_add_right delta _)
theorem positivity_onset : (203/100:ℝ)<projectionThreshold ∧ projectionThreshold≤41/20 ∧
    ∀g:ℝ, g∈positiveParameters ↔ projectionThreshold≤g:=by
  have non:positiveParameters.Nonempty:=⟨_,upper_member⟩
  have bounded:BddBelow positiveParameters:=⟨203/100,fun _g hg=>le_of_lt (lt_of_not_ge (fun le=>strict_nonmember _ le hg))⟩
  have edge:projectionThreshold∈positiveParameters:=closed_parameters.csInf_mem non bounded
  exact ⟨lt_of_not_ge (fun h=>strict_nonmember _ h edge),csInf_le bounded upper_member,
    fun g=>⟨csInf_le bounded,parameters_up edge⟩⟩
theorem closed_positive_iff(g:ℝ):
    (∀x y:H,(x,y)∈G g→0≤(inner ℂ x y).re) ↔ projectionThreshold≤g:=by
  have eq:g∈positiveParameters ↔ boundC roots g 0 true:=by
    constructor
    · intro h n f
      have a:=h n (rx f);have b:=h n (ix f)
      simp only [ite_true,zero_mul,expectation_split]
      exact add_nonneg a b
    · intro h n f
      have q:=h n (fun p=>(f p,0))
      simpa only [ite_true,zero_mul,(pure_real roots g n f).2] using q
  have b:=bounds_original g 0 true
  simp only [ite_true,zero_mul] at b
  exact (eq.trans b).symm.trans (positivity_onset.2.2 g)
theorem closed_gap (g:ℝ)(hg:41/20≤g)(x y:H)(xy:(x,y)∈G g):
    (g-41/20)*onSite roots 0*‖x‖^2≤(inner ℂ x y).re:=by
  let c:=(g-41/20)*onSite roots 0
  have q:boundC roots g c true:=by
    intro n f
    simpa only [ite_true,hi_eq,c] using complex_gap roots g (hi_eq.symm ▸ hg) n 0 f
  simpa only [ite_true,c] using (bounds_original g c true).mp q x y xy
#print axioms positivity_onset
#print axioms closed_positive_iff
end
end LQG.Canonical.ChangingSpinTree.FormRealization
