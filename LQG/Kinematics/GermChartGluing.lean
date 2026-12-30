import LQG.Kinematics.GermCarrierComparison
/-! On an actual unmixed geometric subarc, the local covariance laws
glue to the exact endpoint transport, for every generalized connection.
No continuity or bounded variation of a sample field is assumed. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
private theorem locally_same {α:Type*} (f:ℝ→α) {l h:ℝ}
    (left:∀r∈Icc l h,l<r→∀ᶠq in germ .left r,f q=f r)
    (right:∀r∈Icc l h,r<h→∀ᶠq in germ .right r,f q=f r)
    {x y:ℝ} (hx:x∈Icc l h) (hy:y∈Icc l h):f x=f y:=by
  let S:=Icc l h
  let _ : PreconnectedSpace S:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  apply (show IsLocallyConstant (fun q:S=>f q.val) from ?_).apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr;intro r
  have a:∀ᶠq in germ .left r.val,q∈S→f q=f r.val:=by
    rcases lt_or_eq_of_le r.property.1 with lt|eq
    · exact (left _ r.property lt).mono (fun _ e _=>e)
    · filter_upwards [show Iic r.val∈germ .left r.val from self_mem_nhdsWithin] with q hq
      intro hJ;exact congrArg f (le_antisymm hq (eq.ge.trans hJ.1))
  have b:∀ᶠq in germ .right r.val,q∈S→f q=f r.val:=by
    rcases lt_or_eq_of_le r.property.2 with lt|eq
    · exact (right _ r.property lt).mono (fun _ e _=>e)
    · filter_upwards [show Ici r.val∈germ .right r.val from self_mem_nhdsWithin] with q hq
      intro hJ;exact congrArg f (le_antisymm (hJ.2.trans eq.ge) hq)
  have e:∀ᶠq in 𝓝[Iic r.val] r.val ⊔ 𝓝[Ici r.val] r.val,q∈S→f q=f r.val:=eventually_sup.mpr ⟨a,b⟩
  rw [←nhdsWithin_union,Iic_union_Ici,nhdsWithin_univ] at e
  exact (continuous_subtypeVal.continuousAt.tendsto.eventually e).mono (fun q eq=>eq q.property)
theorem glue_interval (F:Point≃ₜPoint) (A:Pin.Seed→Pin.Seed) (ha:Local F A) (z:Pin.Seed)
    (c d:Track) {s t:ℝ} (image:∀r∈uIcc s t,On F c d r):
    rel (A z) c s t=rel z d (par F c d s) (par F c d t):=by
  let p:=par F c d
  let w (r:ℝ):SU2:=Pin.atParam (A z) c r*(Pin.atParam z d (p r))⁻¹
  have same (r:ℝ) (i:Side) (neighborhood:uIcc s t∈germ i r):∀ᶠq in germ i r,w q=w r:=by
    obtain ⟨k,j,b⟩:=ha c r i
    have e:k=d:=shared_germ F (Filter.mem_of_superset neighborhood image) b.image
    subst k;filter_upwards [b.transport z] with q h
    unfold rel at h
    calc w q=Pin.atParam (A z) c r*((Pin.atParam (A z) c r)⁻¹*Pin.atParam (A z) c q)*(Pin.atParam z d (p q))⁻¹:=by dsimp [w];group
         _=w r:=by rw [h];dsimp [w,p];group
  have a (r:ℝ) (hr:r∈uIcc s t) (lt:min s t<r):∀ᶠq in germ .left r,w q=w r:=by
    apply same;filter_upwards [show Iic r∈germ .left r from self_mem_nhdsWithin,
      show Ioi (min s t)∈germ .left r from mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds lt)] with q hi lo
    exact ⟨lo.le,hi.trans hr.2⟩
  have b (r:ℝ) (hr:r∈uIcc s t) (lt:r < max s t):∀ᶠq in germ .right r,w q=w r:=by
    apply same;filter_upwards [show Ici r∈germ .right r from self_mem_nhdsWithin,
      show Iio (max s t)∈germ .right r from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lt)] with q lo hi
    exact ⟨hr.1.trans lo,hi.le⟩
  have eq:w s=w t:=locally_same w a b left_mem_uIcc right_mem_uIcc
  have k:=congrArg (fun v:SU2=>(Pin.atParam (A z) c s)⁻¹*v*Pin.atParam z d (p t)) eq
  dsimp [w] at k;unfold rel;dsimp [p] at k;group at k ⊢;exact k.symm
#print axioms glue_interval
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
