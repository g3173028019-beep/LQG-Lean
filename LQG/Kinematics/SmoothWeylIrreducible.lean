import LQG.Kinematics.SmoothFluxSampling
import LQG.Kinematics.HolonomyWeylCommutant
/-! Point fluxes lie in the strong-operator closure of Weyl unitaries
smeared by honest compactly supported C∞ Lie-algebra fields; a single
smooth rotation approximates any finite family of arbitrary Hilbert
vectors simultaneously. Consequently the scalar commutant and unique
invariant vacuum require *only smooth* compact smearings. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory Wilson
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false

theorem smooth_strong (n:Plane) (p:Point) (u:SU2) {I:Type*} [Fintype I] (x:I→GlobalH)
    {ε:ℝ} (pos:0<ε) :
    ∃ h:SmoothSmear,∀ i,dist (U n h.field (x i)) (U n (spike p u) (x i))<ε := by
  have near (i:I) : ∃ w:GlobalH,w∈finiteAction n ∧ dist (x i) w<ε/3 := by
    have m : x i∈(finiteAction n).topologicalClosure := by rw [finite_action_dense]; trivial
    exact Metric.mem_closure_iff.mp m (ε/3) (by positivity)
  choose w hw close using near
  choose A affected using fun i=>(show ∃ A:Finset Point,∀ f k:Point→SU2,
    (∀q∈A,f q=k q)→U n f (w i)=U n k (w i) from hw i)
  obtain ⟨h,agree⟩:=interpolate (Finset.univ.biUnion A) p u
  refine ⟨h,?_⟩; intro i
  have eq:=affected i h.field (spike p u) (fun q hq=>agree q (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩))
  calc
    _≤dist (U n h.field (x i)) (U n h.field (w i)) + dist (U n h.field (w i)) (U n (spike p u) (x i)) := dist_triangle _ _ _
    _<ε := by rw [eq,(U _ _).isometry.dist_eq]; rw [←eq,(U _ _).isometry.dist_eq,dist_comm (w i)]; linarith [close i]

theorem smooth_vacuum (v:GlobalH) :
    (∀ n:Plane,∀h:SmoothSmear,U n h.field v=v) ↔ v=vacuum (Wilson.mean v) := by
  constructor
  · intro hv; apply vacuum_only.mp; intro n p g
    by_contra ne
    have pos:0<dist v (U n (spike p g) v):=dist_pos.mpr (Ne.symm ne)
    obtain ⟨s,hs⟩:=smooth_strong n p g (fun _:Unit=>v) pos
    have ht:=hs (); rw [hv n s] at ht; exact (lt_irrefl _ ht)
  · intro eq n h; exact (congrArg (U n h.field) eq).trans ((preserves_vacuum _ _ _).trans eq.symm)

theorem smooth_commutes (T:GlobalH→L[ℂ]GlobalH)
    (hw:∀ n (h:SmoothSmear) v,T (U n h.field v)=U n h.field (T v))
    (n:Plane) (p:Point) (g:SU2) (v:GlobalH) :
    T (U n (spike p g) v)=U n (spike p g) (T v) := by
  by_contra ne
  let A:=U n (spike p g)
  let ε:=dist (T (A v)) (A (T v))
  have pos:0<ε:=dist_pos.mpr ne
  obtain ⟨δ,pδ,step⟩:=Metric.continuousAt_iff.mp (T.continuous.continuousAt (x:=A v)) (ε/2) (half_pos pos)
  let xs:Bool→GlobalH:=fun b=>if b then T v else v
  obtain ⟨s,hs⟩:=smooth_strong n p g xs (lt_min pδ (half_pos pos))
  have lo : dist (U n s.field v) (A v) < min δ (ε/2):=hs false
  have hi : dist (U n s.field (T v)) (A (T v)) < min δ (ε/2):=hs true
  have first:=step (lo.trans_le (min_le_left _ _))
  have last:=hi.trans_le (min_le_right _ _)
  have tri:=dist_triangle (T (A v)) (T (U n s.field v)) (A (T v))
  rw [hw n s] at tri
  rw [hw n s,dist_comm (U n s.field (T v)) (T (A v))] at first
  change ε ≤ _ at tri; linarith

theorem smooth_scalar_commutant (T:GlobalH→L[ℂ]GlobalH)
    (hol:∀ J f v,T (holMul J f v)=holMul J f (T v))
    (weyl:∀ n (h:SmoothSmear) v,T (U n h.field v)=U n h.field (T v)) :
    T=(Wilson.mean (T (vacuum 1))) • ContinuousLinearMap.id ℂ GlobalH :=
  scalar_commutant T hol (smooth_commutes T weyl)

#print axioms smooth_strong
#print axioms smooth_vacuum
#print axioms smooth_scalar_commutant
end LQG.Kinematics.Graph.PL.Surface
