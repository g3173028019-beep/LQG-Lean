import LQG.Geometry.DipoleSeparableShapeBound
/-! Sharpness of the geometry-only separability threshold. The complete
raw local-and-joint shape data of the isotropic noisy dipole have a
finite local quantum product preparation precisely up to v=1/3.
Eight correlated pure preparations and one unpolarized product suffice. -/
namespace LQG.Geometry.DipoleSeparableShapeModel
open Lean.Grind Std
open LQG.Geometry.TetraShapeMagnetic LQG.Geometry.TetraShapePolarization
open LQG.Geometry.TetraShapeRealization LQG.Geometry.TetraDipoleJointReadout
open LQG.Geometry.DipoleSeparableShapeBound
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def axis (half root:R) (k m:Setting) : R := match k,m with
  | .orientation,.orientation=>root | .orientation,_|_,.orientation=>0
  | k,m=>if k=m then 1 else -half
def mirror (x:Shape R) : Shape R := fun m=>if m=.orientation then -(x m) else x m
def neg (x:Shape R) : Shape R := fun m=> -(x m)
def entry (v half root norm:R) (k:Setting) (minus:Bool) : Term R :=
  let F:=if minus then neg (axis half root k) else axis half root k
  ⟨(if k=.orientation then 3 else 2)*norm*v,F,mirror F⟩
def sample (v half root norm:R) : List (Term R) :=
  ⟨1-3*v,fun _=>0,fun _=>0⟩::all.flatMap (fun k=>[entry v half root norm k false,entry v half root norm k true])

theorem neg_ok (x:Shape R) (hx:legal x) : legal (neg x) := by unfold legal neg at *;grind
theorem mirror_ok (x:Shape R) (hx:legal x) : legal (mirror x) := by simp [legal,mirror] at *;grind
theorem axis_ok (half root:R) (h2:2*half=1) (h3:root*root=3) (k:Setting) :
    legal (axis half root k) := by
  have e:4*half^2=1 := by calc
    _=(2*half)^2:=by grind
    _=_:=by rw [h2];grind
  cases k <;> simp [legal,axis] <;> grind

theorem entry_ok (v half root norm:R) (v0:0≤v) (n0:0≤norm) (h2:2*half=1) (h3:root*root=3)
    (k:Setting) (s:Bool) :
    let u:=entry v half root norm k s;0≤u.w ∧ legal u.l ∧ legal u.r := by
  have hs:=axis_ok half root h2 h3 k
  have hz:=OrderedRing.mul_nonneg n0 v0
  have hw:0≤(if k=.orientation then (3:R) else 2)*norm*v := by split <;> grind
  cases s
  · exact ⟨hw,hs,mirror_ok _ hs⟩
  · exact ⟨hw,neg_ok _ hs,mirror_ok _ (neg_ok _ hs)⟩

theorem legal_sample (v half root norm:R) (v0:0≤v) (v1:3*v≤1) (n0:0≤norm)
    (h2:2*half=1) (h3:root*root=3) : allowed (sample v half root norm) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hp
  · simp [legal];grind
  · rcases List.mem_flatMap.mp hp with ⟨k,_,hk⟩
    rcases List.mem_cons.mp hk with rfl|hk
    · exact entry_ok _ _ _ _ v0 n0 h2 h3 k false
    · have h:=List.mem_singleton.mp hk;subst x;exact entry_ok _ _ _ _ v0 n0 h2 h3 k true

theorem unit_weight (v half root norm:R) (h6:6*norm=1) :
    weight (sample v half root norm)=1 := by
  simp [weight,sumF,sample,all,entry];grind
theorem zero_marginal (v half root norm:R) (s:Setting) :
    marginal (sample v half root norm) Term.l s=0 ∧ marginal (sample v half root norm) Term.r s=0 := by
  cases s <;> simp [marginal,sumF,sample,all,entry,mirror,neg] <;> grind

/-- Every entry of the 4×4 actual angular/orientation table, not just
the optimized witness value or just the three diagonal correlations. -/
theorem full_table (v half root norm:R) (h2:2*half=1) (h3:root*root=3) (h6:6*norm=1)
    (s t:Setting) : correlation (sample v half root norm) s t=noisy v s t := by
  have i2:=invTwo (R:=R)
  cases s <;> cases t <;>
    simp [correlation,sumF,sample,all,entry,mirror,neg,axis,noisy,correlation2,Field.div_eq_mul_inv] <;> grind

/-- This criterion is for the whole local-and-joint shape readout:
the local geometry data in every term are realizable (shape_iff) and
their tensor products are mixed with nonnegative weights totalling one.
At v>1/3 the geometric entanglement witness rules out every such model.
This is stronger than the pair-angle CHSH threshold v>4/5. -/
theorem exact_threshold (roots:HasRoots R) (v:R) (v0:0≤v) :
    (∃L:List (Term R),model (noisy v) L) ↔ 3*v≤1 := by
  constructor
  · rintro ⟨L,hL⟩;exact visibility_necessary v L hL
  · intro h
    obtain ⟨r,hr⟩:=roots 3 (by have h:=OrderedRing.zero_lt_one (R:=R);grind)
    let h2:=(2:R)⁻¹;let n:=(6:R)⁻¹
    have p2:2*h2=1:=invTwo (R:=R)
    have p6:6*n=1:=Field.mul_inv_cancel (by have h:=OrderedRing.zero_lt_one (R:=R);grind)
    have n0:0≤n:=by
      have e:0<6*n:=by rw [p6];exact OrderedRing.zero_lt_one
      have he:=OrderedRing.mul_pos_iff.mp e;grind
    exact ⟨sample v h2 r n,legal_sample _ _ _ _ v0 h n0 p2 hr,unit_weight _ _ _ _ p6,
      zero_marginal _ _ _ _,full_table _ _ _ _ p2 hr p6⟩

#print axioms full_table
#print axioms exact_threshold
end LQG.Geometry.DipoleSeparableShapeModel
