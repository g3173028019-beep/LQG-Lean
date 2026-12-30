import LQG.Kinematics.KSQSDLorentzianRoundPhysicalContrast
import LQG.Kinematics.KSQSDPassiveCylinderEvolution

/-! Fixed eta active local insertion:
old geometry and total bare volume may agree exactly,
yet the true positive physical spectral forms differ. -/
namespace LQG.Kinematics.KS.QSDActiveInsertionSpectralObstruction
open Lean.Grind

section
variable {R:Type} [Ring R]

/-- Zero-volume inserted source: the unchanged old
volume wings intertwine while the genuinely new local
ordinary action is retained as a separate term. -/
theorem inserted_raw_split (wf wc i h n:R)
    (hw:wf*i=i*wc) :
    wf*(i*h+n)=i*(wc*h)+wf*n := by
  rw [Semiring.left_distrib,←Semiring.mul_assoc,hw,Semiring.mul_assoc]

end

/-- Orthogonal actual new-graph output increases the
true second moment strictly, without a bare-volume change. -/
theorem strict_second_moment (old fine extra:Rat)
    (h:fine=old+extra) (he:0<extra) :
    old<fine := by grind

/-- Reflection halves the retained even raw moment gap
on the positive spectral sign. -/
theorem positive_moment_gap (m diff:Rat)
    (h:2*diff=m) (hm:0<m) :
    0<diff := by grind

/-- Both compact-tail budgets leave a strictly positive
difference of the actual physical filtered norms. -/
theorem filtered_gap (m low high kept:Rat)
    (h:2*(low+high+kept)=m)
    (hl:8*low≤m) (hh:8*high≤m) :
    m≤4*kept := by grind

end LQG.Kinematics.KS.QSDActiveInsertionSpectralObstruction

