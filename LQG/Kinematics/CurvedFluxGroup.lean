import LQG.Kinematics.CurvedSurfaceMesh
/-! Noncommutative composition of genuine arbitrary-profile, locally
adapted curved fluxes follows from the adapted adjacent-cell formulas,
not from an assumed commutation of different punctures or SO(3) scalars.
At a point the SU(2) order matters. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open PL Finset Set
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
theorem one_unit (v:Seed) (c:AnalyticCurve) (t:ℝ):connection v (arc c t t)=1:=by simp [connection,arc]
theorem after_unit (S:Level) (h:Point→SU2) (v:Seed) (c:AnalyticCurve) (t:ℝ):
    all S h (connection v) (arc c t t)=1:=by rw [realizedAll,one_unit]
theorem factor_mul (S:Level) (h k:Point→SU2) (c:AnalyticCurve) (p t:ℝ):
    factor S (fun x=>h x*k x) c p t=factor S h c p t*factor S k c p t:=by
  by_cases left:active S p (c,t) <;> simp [factor,left]
theorem factor_one (S:Level) (c:AnalyticCurve) (p t:ℝ):
    factor S (fun _=>1) c p t=1:=by simp [factor]
theorem mul_field (S:Level) (h k:Point→SU2) (v:Seed):
    all S h (all S k (connection v))=all S (fun x=>h x*k x) (connection v):=by
  funext e;rcases e with e|⟨c,s,t⟩
  · rfl
  · let A (s t:ℝ):=all S h (all S k (connection v)) (arc c s t)
    let D (s t:ℝ):=all S (fun x=>h x*k x) (connection v) (arc c s t)
    have a:Comp A:=by
      intro r s t;dsimp only [A];rw [realizedAll S k v];exact join S h _ _ _ _ _
    have d:Comp D:=fun r s t=>join S _ v c r s t
    let q:Request:=(c,s,t)
    change A s t=D s t
    apply compare_paths a d S q;intro i
    let l:=site S q i.castSucc;let r:=site S q i.succ
    have lr:l<r:=(monotone_site S q) Fin.castSucc_lt_succ
    have clear:=adapted_cell S q i
    change all S h (all S k (connection v)) (arc c l r)=all S (fun x=>h x*k x) (connection v) (arc c l r)
    rw [link S h _ c lr clear (after_unit ..) (after_unit ..),link S k _ c lr clear (one_unit ..) (one_unit ..),
      link S _ _ c lr clear (one_unit ..) (one_unit ..),factor_mul,factor_mul];group
theorem one_field (S:Level) (v:Seed):all S (fun _=>1) (connection v)=connection v:=by
  funext e;rcases e with e|⟨c,s,t⟩
  · rfl
  · let A (s t:ℝ):=all S (fun _=>1) (connection v) (arc c s t)
    let D (s t:ℝ):=connection v (arc c s t)
    let q:Request:=(c,s,t)
    change A s t=D s t
    apply compare_paths (f:=A) (g:=D) (fun r s t=>join S _ v c r s t) (fun r s t=>arc_join v c r s t) S q;intro i
    let l:=site S q i.castSucc;let r:=site S q i.succ
    have lr:l<r:=(monotone_site S q) Fin.castSucc_lt_succ
    change all S (fun _=>1) (connection v) (arc c l r)=connection v (arc c l r)
    rw [link S _ _ c lr (adapted_cell S q i) (one_unit ..) (one_unit ..),factor_one,factor_one]
    simp
theorem congr_batch (S:Level) (h:Point→SU2) (P:List ℝ) {q:Request} {a b:Edge→SU2} (eq:Agree q a b):
    Agree q (batch S h P a) (batch S h P b):=by
  induction P with | nil=>exact eq | cons p ps ih=>exact congr_pulse ih p h
theorem all_agree (S:Level) (h:Point→SU2) (q:Request) {a b:Edge→SU2} (e:Agree q a b):
    all S h a (.inr q)=all S h b (.inr q):=congr_batch S h _ e q.2.1 left_mem_uIcc q.2.2 right_mem_uIcc
theorem commute_old (S:Level) (h k:Point→SU2) (n:Surface.Plane) (a:Edge→SU2):
    all S h (supportOld n k a)=supportOld n k (all S h a):=by
  funext e;rcases e with e|q
  · rfl
  · exact all_agree S h q (fun _ _ _ _=>rfl)
#print axioms mul_field
#print axioms one_field
#print axioms commute_old
end LQG.Kinematics.Graph.Curved.Flux
