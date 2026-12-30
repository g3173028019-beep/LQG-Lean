import LQG.Kinematics.AtomicSignLaw
import Mathlib.Data.Finset.Powerset
/-! Conditional on the absolute nonzero charges in a Gauss-invariant
state, all their signs are independent fair signs. This is the complete
finite sign orbit, not a symmetry of a single positive or negative
marginal. The distribution of magnitudes can still be correlated. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open SpinAxis Wilson
open scoped ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def orbit {n:Plane} (q:Physical n):Finset (Physical n) :=
  q.val.support.powerset.image (fun A:Finset Point=>reflected (A:Set Point) q)
theorem sign_injective {n:Plane} (q:Physical n):
    Set.InjOn (fun A:Finset Point=>reflected (A:Set Point) q) (q.val.support.powerset:Set (Finset Point)):=by
  intro A hA B hB eq;ext p
  have e:=congrArg (fun v:Physical n=>v.val p) eq
  change signs (A:Set Point) q.val p=signs (B:Set Point) q.val p at e
  simp only [signs_apply,Finset.mem_coe] at e
  have ap:A⊆q.val.support:=Finset.mem_powerset.mp hA
  have bp:B⊆q.val.support:=Finset.mem_powerset.mp hB
  by_cases a:p∈A <;> by_cases b:p∈B <;> simp [a,b] at e ⊢
  · exact (Finsupp.mem_support_iff.mp (ap a)) (by omega)
  · exact (Finsupp.mem_support_iff.mp (bp b)) (by omega)
theorem orbit_card {n:Plane} (q:Physical n):(orbit q).card=2^q.val.support.card:=by
  rw [orbit,Finset.card_image_of_injOn (sign_injective q),Finset.card_powerset]
theorem in_orbit {n:Plane} (q k:Physical n):
    k∈orbit q ↔ ∀p,|k.val p|=|q.val p| := by
  constructor
  · intro h;obtain ⟨A,_,eq⟩:=Finset.mem_image.mp h;subst k;intro p
    change |signs (A:Set Point) q.val p|=|q.val p|
    rw [signs_apply];split_ifs <;> simp
  · intro h
    let A:=q.val.support.filter (fun p=>q.val p≠k.val p)
    apply Finset.mem_image.mpr;refine ⟨A,Finset.mem_powerset.mpr (Finset.filter_subset ..),?_⟩
    apply Subtype.ext;ext p;change signs (A:Set Point) q.val p=k.val p
    rw [signs_apply]
    by_cases eq:q.val p=k.val p
    · simp [A,eq]
    · have neg:q.val p= -(k.val p):=(abs_eq_abs.mp (h p).symm).resolve_left eq
      have nz:q.val p≠0:=by intro z;rw [z] at neg eq;omega
      have ha:p∈A:=Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr nz,eq⟩
      rw [if_pos (show p∈(A:Set Point) from ha),neg,neg_neg]
theorem orbit_mass (n:Plane) (d:Point→Direction) (v:fixedSpace) (q:Physical n):
    (∑k ∈ orbit q,mass n d v.val k)=(2:ℝ≥0∞)^q.val.support.card*mass n d v.val q:=by
  calc _=∑_k ∈ orbit q,mass n d v.val q:=Finset.sum_congr rfl (fun k h=>equal_magnitude_mass n d v k q ((in_orbit q k).mp h))
       _=_:=by simp [orbit_card,nsmul_eq_mul]
#print axioms in_orbit
#print axioms orbit_mass
end LQG.Kinematics.Graph.PL.Surface.Joint
