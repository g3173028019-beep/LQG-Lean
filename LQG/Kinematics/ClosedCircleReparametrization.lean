import LQG.Kinematics.ClosedAnalyticCircleHaar
/-! Circle holonomy is independent of the choice of seam and of either
orientation. An invertible lift of a circle reparametrization acts on the
same sample space. The deck generator reverses when the circle reverses;
the endpoint section changes by a point-dependent, generally
noncommutative frame rotation. These changes cannot be treated as
independent deterministic rotations of the Wilson loop. -/
noncomputable section
namespace LQG.Kinematics.Graph.ClosedCircle
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
set_option backward.isDefEq.respectTransparency false

structure Lift where
  f : ℝ ≃ ℝ
  deg : ℤ
  orientation : deg=1 ∨ deg= -1
  equivariant : ∀ (s : ℝ) (n : ℤ), f (s+n)=f s+((deg*n:ℤ):ℝ)

namespace Lift
variable (F : Lift)
theorem degree_sq (n : ℤ) : F.deg*(F.deg*n)=n := by
  rcases F.orientation with h|h <;> simp [h]
def inverse : Lift where
  f:=F.f.symm
  deg:=F.deg
  orientation:=F.orientation
  equivariant:=by
    intro s n
    apply F.f.injective
    rw [Equiv.apply_symm_apply,F.equivariant,Equiv.apply_symm_apply,F.degree_sq]

theorem decompose (s : ℝ) : F.f s=F.f (phase s).val+((F.deg*⌊s⌋:ℤ):ℝ) := by
  calc
    _=F.f ((phase s).val+(⌊s⌋:ℝ)) := congrArg F.f (Int.fract_add_floor s).symm
    _=_ := F.equivariant ..
theorem phase_representative (s : ℝ) : phase (F.f (phase s).val)=phase (F.f s) := by
  conv_rhs=>rw [F.decompose s,phase_deck]

def phaseMap : Phase ≃ Phase where
  toFun x:=phase (F.f x.val)
  invFun x:=phase (F.f.symm x.val)
  left_inv:=by
    intro x
    change phase (F.inverse.f (phase (F.f x.val)).val)=x
    rw [F.inverse.phase_representative]
    change phase (F.f.symm (F.f x.val))=x
    rw [Equiv.symm_apply_apply,phase_on_cut]
  right_inv:=by
    intro x;rw [F.phase_representative,Equiv.apply_symm_apply,phase_on_cut]

def pull (w : Sample) : Sample :=
  (fun x=>lifted w (F.f x.val), w.2 ^ F.deg)
theorem pull_frame (w : Sample) (s : ℝ) : lifted (F.pull w) s=lifted w (F.f s) := by
  change (w.2^F.deg)^⌊s⌋ * lifted w (F.f (phase s).val)=_
  conv_rhs=>rw [F.decompose s,frame_deck]
  rw [zpow_mul]
theorem pull_transport (w : Sample) (s t : ℝ) : transport (F.pull w) s t=transport w (F.f s) (F.f t) := by
  simp only [transport,pull_frame]

/-- The seam can be translated by an arbitrary real number, without
preserving the old seam or even a single old partition vertex. -/
def rotation (a : ℝ) : Lift where
  f:={toFun:=fun x=>x+a,invFun:=fun x=>x-a,left_inv:=by intro;simp,right_inv:=by intro;simp}
  deg:=1
  orientation:=Or.inl rfl
  equivariant:=by intros; simp;ring
def reflection : Lift where
  f:={toFun:=fun x=> -x,invFun:=fun x=> -x,left_inv:=by intro;simp,right_inv:=by intro;simp}
  deg:= -1
  orientation:=Or.inr rfl
  equivariant:=by intros;simp
#print axioms pull_transport
end Lift
end LQG.Kinematics.Graph.ClosedCircle
