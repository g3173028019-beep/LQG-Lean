import LQG.Continuum.HanPhysicalBoostLock
/-! A uniform two-incidence estimate for the actual pinned Lorentz
frames at one spatial-temporal site. This uses compact Cartan tubes,
not independence of the wedge variables. -/
noncomputable section
open Set Real
open scoped Pointwise
namespace LQG.Continuum.HanBulk
open Pocket CubeStar HanPolar BoostRadial BoostJet LQG.SpinFoam LQG.SpinFoam.LightlikePort LQG.SpinFoam.Edge
theorem radius_nonneg (G:Frame):0 ≤ rDist G:=arcosh_nonneg (coshDist_at_least_one G)
theorem radius_inv (G:Frame):rDist G⁻¹=rDist G:=by unfold rDist;rw [inv_coshDist]
theorem radius_compact {G:Frame}(h:G∈compactK):rDist G=0:=by
  obtain ⟨u,rfl⟩:=h;exact compact_rapidity u
theorem uniform_radius_product {d:ℝ}(dp:0<d):
 ∃b:ℝ,0 < b ∧ b ≤ d ∧ ∀A B:Frame,rDist A < b → rDist B < b → rDist (A*B)<d:=by
  let K:Set (Frame×Frame):=(tube ×ˢ tube) ∩ {p|d ≤ rDist (p.1*p.2)}
  have Kc:IsCompact K:=(tube_compact.prod tube_compact).inter_right (isClosed_le continuous_const (group_rapidity_cont.comp (continuous_fst.mul continuous_snd)))
  let f(p:Frame×Frame):=max (rDist p.1) (rDist p.2)
  have fc:Continuous f:=(group_rapidity_cont.comp continuous_fst).max (group_rapidity_cont.comp continuous_snd)
  by_cases K0:K.Nonempty
  · obtain ⟨p,hp,lower⟩:=Kc.exists_isMinOn K0 fc.continuousOn
    have q:0 < f p:=by
      by_contra! z
      have a:rDist p.1=0:=le_antisymm ((le_max_left ..).trans z) (radius_nonneg _)
      have b:rDist p.2=0:=le_antisymm ((le_max_right ..).trans z) (radius_nonneg _)
      have c:=radius_compact (compactK.mul_mem (compact_of_zero a) (compact_of_zero b))
      have h:d ≤ rDist (p.1*p.2):=hp.2
      linarith
    let b:=min d (min 1 (f p))
    have b1:b ≤ 1:=(min_le_right ..).trans (min_le_left ..)
    refine ⟨b,lt_min dp (lt_min zero_lt_one q),min_le_left ..,?_⟩
    intro A B a h;by_contra! bad
    have M:(A,B)∈K:=⟨⟨bounded_in_tube (a.le.trans b1),bounded_in_tube (h.le.trans b1)⟩,bad⟩
    have lo:f p ≤ f (A,B):=lower M
    have hi:f (A,B)<b:=max_lt a h
    have bs:b ≤ f p:=min_le_of_right_le (min_le_right 1 (f p))
    exact hi.not_ge (bs.trans lo)
  · refine ⟨min d 1,lt_min dp zero_lt_one,min_le_left ..,?_⟩
    intro A B a h;by_contra! bad
    exact K0 ⟨(A,B),⟨bounded_in_tube (a.le.trans (min_le_right ..)),bounded_in_tube (h.le.trans (min_le_right ..))⟩,bad⟩
theorem pinned_radius_cover {d:ℝ}(dp:0<d):
 ∃b:ℝ,0 < b ∧ ∀(x:CubeStar.Config)(i:Fin 7),d ≤ rDist (x i) →
 ∃p:Plane×Fin 4,b ≤ rDist ((G x (corner p.1 p.2))⁻¹) :=by
  obtain ⟨b,bp,bd,H⟩:=uniform_radius_product dp
  refine ⟨b,bp,?_⟩;intro x i e;by_contra! good
  have adj {i j:Half}(a:adjacent i j):rDist ((pin x i)⁻¹*pin x j)<b:=by
    obtain ⟨t,k,eq|eq⟩:=a
    · have h:=good (t,k)
      simp only [radius_inv,G] at h;rw [eq] at h;exact h
    · have h:=good (t,k);dsimp only [G] at h
      rw [eq] at h;simpa using h
  have zero:pin x 0=1:=rfl
  have compactUnit:rDist (1:Frame)=0:=radius_compact compactK.one_mem
  change d ≤ rDist (pin x i.succ) at e
  rcases pinned_paths i.succ with q|q|⟨q,s⟩
  · rw [q,zero,compactUnit] at e;exact dp.not_ge e
  · have a:=adj q;rw [zero,inv_one,one_mul] at a;exact (a.trans_le bd).not_ge e
  · have a:=adj q;rw [zero,inv_one,one_mul] at a
    have j:=H _ _ a (adj s)
    rw [←mul_assoc,mul_inv_cancel,one_mul] at j
    exact j.not_ge e
#print axioms uniform_radius_product
#print axioms pinned_radius_cover
end LQG.Continuum.HanBulk
