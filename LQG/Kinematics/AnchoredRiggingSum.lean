import LQG.Kinematics.AnchoredPhysicalHilbert
import LQG.Kinematics.AnchoredOrbitMatrix
/-! Equality to the actual graph-averaged diffeomorphism rigging sum:
average the intertwiner over realized finite graph symmetries, then
count spatial color placements once (cosets of the ambient stabilizer).
Arbitrary finite Gauss test packets are covered by the double sum. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL MeasureTheory
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Position (n:Pin.Color):=G ⧸ Little n
def place (n:Pin.Color):Position n→Pin.Color:=MulAction.ofQuotientStabilizer G n
theorem inject_place (n:Pin.Color):Function.Injective (place n):=MulAction.injective_ofQuotientStabilizer G n
theorem place_mk (n:Pin.Color) (F:G):place n (QuotientGroup.mk F)=F•n:=rfl
theorem place_out (n:Pin.Color) (q:Position n):q.out•n=place n q:=by rw [←place_mk,QuotientGroup.out_eq']
def matrix (n:Pin.Color) (x:block n) (m:Pin.Color) (y:block m) (q:Position n):ℂ:=inner ℂ (gauss q.out (average n x.val)) y.val
theorem matrix_at (n:Pin.Color) (x:block n) (m:Pin.Color) (y:block m) (q:Position n):
    matrix n x m y q=if place n q=m then inner ℂ (transfer n x.val) (transfer m y.val) else 0:=by
  have a:average n x.val=(project n x.val).val:=congrArg (fun z:fixedBlock n=>z.val) (average_is_projector n x)
  by_cases h:place n q=m
  · rw [matrix,a,if_pos h,match_gram q.out ((place_out n q).trans h)]
  · rw [matrix,if_neg h]
    apply perpendicular (show q.out•n≠m from fun e=>h ((place_out n q).symm.trans e)) _ y.property
    exact block_moves _ _ (averaged_fixed n x).1
theorem counted (n:Pin.Color) (x:block n) (m:Pin.Color) (y:block m):
    HasSum (matrix n x m y) (inner ℂ (transfer n x.val) (transfer m y.val)):=by
  by_cases eq:cls m=cls n
  · obtain ⟨F,e⟩:=(same m n).mp eq;let q:Position n:=QuotientGroup.mk F
    have matchp:place n q=m:=e
    have none (r:Position n) (hr:r≠q):matrix n x m y r=0:=by
      rw [matrix_at,if_neg];intro h;exact hr (inject_place n (h.trans matchp.symm))
    have sum:=hasSum_single (f:=matrix n x m y) q none
    rwa [matrix_at,if_pos matchp] at sum
  · have miss:=miss_gram (Ne.symm eq) x.val y.val
    have zero:matrix n x m y=(fun _:Position n=>(0:ℂ)):=by
      funext q;rw [matrix_at,miss];split <;> rfl
    rw [miss,zero];exact hasSum_zero
theorem expansion (p:Test):rig p=∑n∈p.support,transfer n (p n).val:=by
  have e:∑n∈p.support,atom n (p n)=p:=DirectSum.sum_support_of p
  have h:=congrArg rig e;simp only [map_sum,rig_atom] at h;exact h.symm
theorem packet_count (p r:Test):physicalForm p r=
    ∑n∈p.support,∑m∈r.support,∑'q:Position n,matrix n (p n) m (r m) q:=by
  rw [physicalForm,expansion p,expansion r];simp only [sum_inner,inner_sum,(counted ..).tsum_eq];rw [Finset.sum_comm]
#print axioms counted
#print axioms packet_count
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
