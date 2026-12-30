import LQG.Kinematics.ClosedCarrierLocatedFlux
/-! Flux translations at distinct real punctures of a cyclic carrier
commute as operations even when the smearing elements themselves do
not commute in SU(2). This follows from their ordered action on actual
frames and on the nonseparating monodromy. Gauge rotation transports
the inserted internal direction by the *value at the puncture*. -/
namespace LQG.Kinematics.ClosedCarrier.Field.Mark
universe u v
open Laws
variable {P:Type v} {G:Type u} [One G] [Mul G] [Inv G] [Laws G] {b:P}
variable (p q:Mark P b)
structure Earlier (p q:Mark P b):Prop where
  pBefore:q.after p.site=false
  qAfter:p.after q.site=true
  nested:∀x,q.after x=true→p.after x=true
theorem earlier_frame (pq:Earlier p q) (k:G) (A:Field P G):
    (q.insert k A).frame b p.site=A.frame b p.site:=by rw [q.new_frame];simp only [changed,pq.pBefore,Bool.false_eq_true,ite_false]
theorem later_frame (pq:Earlier p q) (k:G) (A:Field P G):
    (p.insert k A).frame b q.site=p.loss k A*A.frame b q.site:=by rw [p.new_frame];simp only [changed,pq.qAfter,ite_true]
theorem earlier_loss (pq:Earlier p q) (k h:G) (A:Field P G):
    p.loss k (q.insert h A)=p.loss k A:=by unfold loss;rw [earlier_frame p q pq]
theorem later_loss (pq:Earlier p q) (k h:G) (A:Field P G):
    q.loss h (p.insert k A)=p.loss k A*q.loss h A*(p.loss k A)⁻¹:=by
  change (p.insert k A).frame b q.site*h⁻¹*((p.insert k A).frame b q.site)⁻¹=_
  rw [later_frame p q pq];simp only [loss,inv_mul,assoc]
theorem commute (pq:Earlier p q) (k h:G) (A:Field P G):
    p.insert k (q.insert h A)=q.insert h (p.insert k A):=by
  apply normal_form_eq b
  · intro x;rw [p.new_frame,q.new_frame]
    cases a:p.after x <;> cases f:q.after x
    · simp only [changed,a,f,Bool.false_eq_true,ite_false,q.new_frame,p.new_frame]
    · have bad:=pq.nested x f;rw [a] at bad;contradiction
    · simp only [changed,a,f,Bool.false_eq_true,ite_false,ite_true,q.new_frame,p.new_frame,earlier_loss p q pq]
    · simp only [changed,a,f,ite_true,q.new_frame,p.new_frame,earlier_loss p q pq,later_loss p q pq,assoc,inv_left]
  · rw [p.new_cycle,q.new_cycle,q.new_cycle,p.new_cycle,earlier_loss p q pq,later_loss p q pq]
    simp only [assoc,inv_left]
theorem gauge_loss (k:G) (g:P→G) (A:Field P G):
    p.loss (g p.site*k*(g p.site)⁻¹) (gauge g A)=g b*p.loss k A*(g b)⁻¹:=by
  simp only [loss,frame,gauge,inv_mul,inv_inv,assoc,inv_right,inv_left]
theorem gauge_action (k:G) (g:P→G) (A:Field P G):
    p.insert (g p.site*k*(g p.site)⁻¹) (gauge g A)=gauge g (p.insert k A):=by
  apply normal_form_eq b
  · intro x;rw [p.new_frame]
    change _=g b*(p.insert k A).frame b x*(g x)⁻¹
    rw [p.new_frame];cases h:p.after x <;>
      simp only [changed,h,Bool.false_eq_true,ite_false,ite_true] <;>
      try rw [p.gauge_loss]
    all_goals simp only [frame,gauge,assoc,inv_left]
  · rw [p.new_cycle,p.gauge_loss]
    change _=g b*(p.insert k A).monodromy b*(g b)⁻¹
    rw [p.new_cycle]
    simp only [monodromy,gauge,assoc,inv_left]
#print axioms commute
#print axioms gauge_action
end LQG.Kinematics.ClosedCarrier.Field.Mark
