import LQG.Kinematics.FluxPlaneCut
import LQG.Kinematics.AxisGroup
/-! Exponentiated surface flux on the full polygonal AL measure. For an
oriented affine plane and arbitrary SU(2) field on it, every crossing
gets a noncommuting insertion between the actual sub-edge holonomies.
Convention for surface endpoints: only the incident positive germ is
acted on. Tangent segments are unchanged; reversed crossings insert h⁻¹.
This is one explicit endpoint choice, not the symmetric half-weight rule. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory MeasureTheory.Measure
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def insert (n:Plane) (u:SU2) (a:Segment→SU2) (x y:Point) : SU2 :=
  a (x,hit n x y)*u*a (hit n x y,y)
def rotate (n:Plane) (h:Point→SU2) (a:Segment→SU2) (s:Segment) : SU2 :=
  if 0<n s.1 then
    if 0<n s.2 then a s else insert n (h (hit n s.1 s.2))⁻¹ a s.1 s.2
  else if 0<n s.2 then insert n (h (hit n s.1 s.2)) a s.1 s.2 else a s

theorem positive_crossing {n:Plane} {x y:Point} (l:n x≤0) (r:0<n y) (h:Point→SU2) (a:Segment→SU2) :
    rotate n h a (x,y)=a (x,hit n x y)*h (hit n x y)*a (hit n x y,y) := by simp [rotate,not_lt.mpr l,r,insert]
theorem negative_crossing {n:Plane} {x y:Point} (l:0<n x) (r:n y≤0) (h:Point→SU2) (a:Segment→SU2) :
    rotate n h a (x,y)=a (x,hit n x y)*(h (hit n x y))⁻¹*a (hit n x y,y) := by simp [rotate,l,not_lt.mpr r,insert]
theorem same_side {n:Plane} {x y:Point} (s : (0<n x ↔ 0<n y)) (h:Point→SU2) (a:Segment→SU2) :
    rotate n h a (x,y)=a (x,y) := by by_cases hx:0<n x <;> simp [rotate,hx,←s]

theorem rotate_meas (n:Plane) (h:Point→SU2) : Measurable (rotate n h) := by
  apply measurable_pi_iff.mpr; rintro ⟨x,y⟩
  by_cases hx:0<n x <;> by_cases hy:0<n y <;> simp only [rotate,hx,hy,ite_false,ite_true,insert] <;> fun_prop

theorem insert_frame (n:Plane) (u:SU2) (a:Frames) (x y:Point) :
    insert n u (field a) x y =
    (a (carrier x y,x))⁻¹ * (a (carrier x y,hit n x y)*u*(a (carrier x y,hit n x y))⁻¹)*a (carrier x y,y) := by
  have hx : x∈carrier x y := left_mem_affineSpan_pair _ _ _
  have hy : y∈carrier x y := right_mem_affineSpan_pair _ _ _
  rw [insert,ratio_on_line a (r:=x) (s:=y) rfl hx (hit_mem _ _ _),ratio_on_line a (r:=x) (s:=y) rfl (hit_mem _ _ _) hy]
  group

theorem rotate_field (n:Plane) (h:Point→SU2) (a:Frames) : field (rotateFrame n h a)=rotate n h (field a) := by
  funext s; rcases s with ⟨x,y⟩
  by_cases hx:0<n x <;> by_cases hy:0<n y
  · rw [same_side (iff_of_true hx hy)]
    by_cases c:Cuts n (carrier x y)
    · simp [field,ends,rotateFrame,twist,positive,baseFlag,c,hx,hy,mul_assoc]
    · simp [field,ends,rotateFrame,twist,positive,baseFlag,c]
  · have ne : n y≠n x := by linarith
    rw [negative_crossing hx (le_of_not_gt hy),←insert,insert_frame]
    simp [field,ends,rotateFrame,twist,positive,baseFlag,cuts_transverse ne,hx,hy,pin_is_hit ne,mul_assoc]
  · have ne : n y≠n x := by linarith
    rw [positive_crossing (le_of_not_gt hx) hy,←insert,insert_frame]
    simp [field,ends,rotateFrame,twist,positive,baseFlag,cuts_transverse ne,hx,hy,pin_is_hit ne,mul_assoc]
  · rw [same_side (iff_of_false hx hy)]
    simp [field,ends,rotateFrame,twist,positive,baseFlag,hx,hy]

theorem flux_haar (n:Plane) (h:Point→SU2) : MeasurePreserving (rotate n h) law law := by
  refine ⟨rotate_meas _ _,?_⟩; rw [law,Measure.map_map (rotate_meas _ _) measurable_field]
  have eq : rotate n h ∘ field=field ∘ rotateFrame n h := funext (fun a=>(rotate_field n h a).symm)
  rw [eq,← Measure.map_map measurable_field (rotateFrame_haar n h).measurable,(rotateFrame_haar n h).map_eq]

theorem rotate_one_frame (n:Plane) (a:Frames) : rotateFrame n (fun _=>1) a=a := by
  funext i; by_cases c:positive n i <;> simp [rotateFrame,twist,c]
#print axioms positive_crossing
#print axioms rotate_field
#print axioms flux_haar
end LQG.Kinematics.Graph.PL.Surface
