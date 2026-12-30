import LQG.Kinematics.SurfaceFluxHaar
import LQG.Kinematics.PolygonalSubdivision
/-! An affine plane in R³, given by a real affine defining function. When
the endpoint heights differ the supporting line has a unique intersection
with the plane. Its actual marked frame is kept fixed. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory AffineSubspace
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
abbrev Plane := Point→ᵃ[ℝ] ℝ
def Cuts (n:Plane) (L:Line) := ∃! p:Point,p∈L ∧ n p=0
def pin (n:Plane) (L:Line) : Point := if yes:Cuts n L then yes.exists.choose else 0
theorem pin_spec {n:Plane} {L:Line} (h:Cuts n L) : pin n L∈L ∧ n (pin n L)=0 := by
  simpa [pin,h] using h.exists.choose_spec
def positive (n:Plane) (i:Flag) := Cuts n i.1 ∧ 0<n i.2
def baseFlag (n:Plane) (i:Flag) : Flag := (i.1,pin n i.1)
theorem pinned (n:Plane) (i:Flag) (a:positive n i) : ¬ positive n (baseFlag n i) := by
  intro yes
  exact (lt_irrefl (0:ℝ)) ((pin_spec a.1).2 ▸ yes.2)

def hit (n:Plane) (x y:Point) : Point := AffineMap.lineMap x y (-n x/(n y-n x))
theorem hit_mem (n:Plane) (x y:Point) : hit n x y∈carrier x y :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_,rfl⟩
theorem hit_zero {n:Plane} {x y:Point} (ne:n y≠n x) : n (hit n x y)=0 := by
  rw [hit,n.apply_lineMap,AffineMap.lineMap_apply_module',smul_eq_mul]
  field_simp [sub_ne_zero.mpr ne]; ring
theorem cuts_transverse {n:Plane} {x y:Point} (ne:n y≠n x) : Cuts n (carrier x y) := by
  refine ⟨hit n x y,⟨hit_mem _ _ _,hit_zero ne⟩,?_⟩
  rintro p ⟨hp,zero⟩; obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  rw [n.apply_lineMap,AffineMap.lineMap_apply_module',smul_eq_mul] at zero
  have et : t= -n x/(n y-n x) := (eq_div_iff (sub_ne_zero.mpr ne)).mpr (by linarith)
  exact congrArg (AffineMap.lineMap x y) et

theorem pin_is_hit {n:Plane} {x y:Point} (ne:n y≠n x) : pin n (carrier x y)=hit n x y :=
  (cuts_transverse ne).unique (pin_spec (cuts_transverse ne)) ⟨hit_mem _ _ _,hit_zero ne⟩

theorem hit_interior {n:Plane} {x y:Point} (hx:n x<0) (hy:0<n y) :
    hit n x y ∈ openSegment ℝ x y := by
  apply lineMap_mem_openSegment
  have d : 0<n y-n x := by linarith
  exact ⟨div_pos (neg_pos.mpr hx) d,(div_lt_one d).mpr (by linarith)⟩

theorem ratio_on_line (a:Frames) {r s x y:Point} {L:Line} (eq:carrier r s=L)
    (hx:x∈L) (hy:y∈L) : field a (x,y)=(a (L,x))⁻¹*a (L,y) := by
  by_cases h:x=y
  · subst y; simp [unit]
  · simp [field,ends,carrier_selected eq hx hy h]

def rotateFrame (n:Plane) (h:Point→SU2) :=
  twist (positive n) (baseFlag n) (fun i=>h (pin n i.1))

theorem rotateFrame_haar (n:Plane) (h:Point→SU2) : MeasurePreserving (rotateFrame n h) (edgeLaw Flag) (edgeLaw Flag) :=
  twist_haar _ _ _ (pinned n)

theorem rotateFrame_mul (n:Plane) (h k:Point→SU2) (a:Frames) :
    rotateFrame n h (rotateFrame n k a)=rotateFrame n (fun p=>h p*k p) a :=
  twist_mul _ _ _ _ (pinned n) _

#print axioms hit_interior
#print axioms rotateFrame_haar
end LQG.Kinematics.Graph.PL.Surface
