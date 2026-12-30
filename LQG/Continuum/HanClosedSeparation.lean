import LQG.Continuum.HanNoncompactTightness
import LQG.Continuum.FiniteReadoutSeparation
/-! Compact separation in the *original* seven noncompact variables per
site, not their independent wedge images. Any closed set missing the true
peak incurs a fixed loss at some physical plaquette, including sequences
that try to escape to infinity. -/
noncomputable section
open Finset Set Real
namespace LQG.Continuum.Pocket
open CubeStar HanPolar BoostRadial BoostJet
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem compact_loss {δ:Axis→V}{g:ℝ}{K:Set (CubeStar.Field V)}(hc:IsCompact K)(escape:∀X∈K,¬peaked δ g X):
 ∃c:ℝ,c<1 ∧ ∀X∈K,∃p:V×Plane,|rows δ g p.1 p.2 X 0| ≤ c:=by
  let f(p:V×Plane)(X:CubeStar.Field V):ℝ:=|rows δ g p.1 p.2 X 0|
  exact FiniteRead.compact_separates (f:=f) (fun p=>(rows_cont δ g p.1 p.2 0).abs) (fun p X=>rows_bound δ g p.1 p.2 X 0)
    hc (fun X hx h=>escape X hx (fun v d=>h (v,d)))
theorem closed_loss {δ:Axis→V}{g:ℝ}{E:Set (CubeStar.Field V)}(e:IsClosed E)(escape:∀X∈E,¬peaked δ g X):
 ∃c:ℝ,c<1 ∧ ∀X∈E,∃p:V×Plane,|rows δ g p.1 p.2 X 0| ≤ c:=by
  obtain ⟨c,c1,K⟩:=compact_loss ((box_compact (V:=V)).inter_right e) (fun X x=>escape X x.2)
  let w:=max (capR 1) floorQ
  have w1:w<1:=max_lt (cap_strict (by norm_num)) (by norm_num [floorQ])
  refine ⟨max c w,max_lt c1 w1,?_⟩
  intro X x
  by_cases good:X∈box V
  · obtain ⟨p,hp⟩:=K X ⟨good,x⟩;exact ⟨p,hp.trans (le_max_left ..)⟩
  · have neg:¬∀v d k,rDist (unrotated δ v d k X) ≤ 1:=fun f=>good (wedge_to_box δ X f)
    push_neg at neg
    obtain ⟨v,d,k,h⟩:=neg
    have H:X∈awayBoost δ (v,d) k 1:=h.le
    have Q:=rapidity_forces δ g (v,d) k (by norm_num:0<(1:ℝ)) H
    exact ⟨(v,d),le_trans (show |rows δ g v d X 0| ≤ w from Q) (le_max_right ..)⟩
#print axioms compact_loss
#print axioms closed_loss
end LQG.Continuum.Pocket
