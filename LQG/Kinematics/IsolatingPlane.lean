import LQG.Kinematics.ContinuousSurfaceChart
import Mathlib.Order.Interval.Set.Infinite
/-! A genuine spatial plane and puncture isolating *any* specified atom
of a finite polygonal chart. Distinct supporting lines can cross, so the
puncture must avoid their finitely many intersection points. Collinear
other atoms cannot straddle the chosen intermediate coordinate. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open AffineSubspace Finset
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false

def loc (J:Finset Segment) (i:Atoms J) := (canonicalGrid J).segment i
structure Isolates (J:Finset Segment) (i:Atoms J) (n:Plane) (p:Point) : Prop where
  left : n (loc J i).1<0
  right : 0<n (loc J i).2
  marked : hit n (loc J i).1 (loc J i).2=p
  alone (j:Atoms J) : j≠i →
    ((0<n (loc J j).1 ↔ 0<n (loc J j).2) ∨ hit n (loc J j).1 (loc J j).2≠p)

private def witness (k l:Line) : Point :=
  if h:∃x:Point,x∈k ∧ x∈l then h.choose else 0
private theorem on_the_other (J:Finset Segment) {k l:lines J} (ne:k≠l) {p:Point}
    (hk:p∈k.val) (hl:p∈l.val) : p=witness k l := by
  have ex : ∃x:Point,x∈k.val ∧ x∈l.val := ⟨_,hk,hl⟩
  have h:=ex.choose_spec
  rw [witness,dif_pos ex]
  by_contra neq
  obtain ⟨a,_,ha⟩:=valid_line J k
  obtain ⟨b,_,hb⟩:=valid_line J l
  have one:=carrier_selected ha hk h.1 neq
  have two:=carrier_selected hb hl h.2 neq
  exact ne (Subtype.ext (one.symm.trans two))

def level (d:Fin 3) (r:ℝ) : Plane :=
  (LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) d).toAffineMap +ᵥ (AffineMap.const ℝ Point (-r))
@[simp] theorem level_val (d:Fin 3) (r:ℝ) (p:Point) : level d r p=p d-r := by
  change p d + -r = p d-r; rfl

theorem exists_isolating_plane (J:Finset Segment) (i:Atoms J) :
    ∃ n:Plane,∃p:Point, Isolates J i n p := by
  rcases i with ⟨k,i⟩
  let d:=axis J k
  let x:Point:=(points J k i.castSucc).val
  let y:Point:=(points J k i.succ).val
  have ltSite {j l:Fin (length J k+1)} (h:j<l) :
      (points J k j).val d < (points J k l).val d := by
    rw [←show axis J k=d from rfl,coordinates,coordinates]
    exact (order J k).strictMono h
  have ordered : x d<y d := ltSite (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  let forbidden:Finset ℝ:=univ.image (fun l:lines J=>(witness k l) d)
  obtain ⟨r,⟨xr,ry⟩,avoid⟩ := (Set.Ioo_infinite ordered).exists_notMem_finset forbidden
  let n:=level d r
  let p:=hit n x y
  have nx:n x<0 := sub_neg.mpr xr
  have ny:0<n y := sub_pos.mpr ry
  have pp:n p=0 := hit_zero (by linarith : n y≠n x)
  have pr:p d=r := sub_eq_zero.mp pp
  have inh: p∈k.val := by
    have line := (canonicalGrid J).lineEq k i
    change carrier x y=k.val at line
    exact line ▸ hit_mem n x y
  refine ⟨n,p,⟨nx,ny,rfl,?_⟩⟩
  rintro ⟨l,j⟩ diff
  by_cases same:l=k
  · subst l
    left
    have neq : j≠i := by rintro rfl; exact diff rfl
    rcases lt_or_gt_of_ne neq with smaller|larger
    · have ord1 := ltSite (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      have ord2 : (points J k j.succ).val d≤x d := by
        change (points J k j.succ).val d≤(points J k i.castSucc).val d
        rcases lt_or_eq_of_le (show j.succ ≤ i.castSucc by exact smaller) with h|h
        · exact (ltSite h).le
        · rw [h]
      change (0<(points J k j.castSucc).val d-r ↔ 0<(points J k j.succ).val d-r); constructor <;> intro h <;> linarith
    · have ord1 := ltSite (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      have ord2 : y d≤(points J k j.castSucc).val d := by
        change (points J k i.succ).val d≤(points J k j.castSucc).val d
        rcases lt_or_eq_of_le (show i.succ ≤ j.castSucc by exact larger) with h|h
        · exact (ltSite h).le
        · rw [h]
      change (0<(points J k j.castSucc).val d-r ↔ 0<(points J k j.succ).val d-r); constructor <;> intro h <;> linarith
  · right; intro eq
    have line:= (canonicalGrid J).lineEq l j
    change carrier (loc J ⟨l,j⟩).1 (loc J ⟨l,j⟩).2=l.val at line
    have hp : p∈l.val := by rw [←eq,←line]; exact hit_mem _ _ _
    have pt:=on_the_other J (Ne.symm same) inh hp
    exact avoid (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,(congrFun pt d).symm.trans pr⟩)

#print axioms exists_isolating_plane
end LQG.Kinematics.Graph.PL.Surface
