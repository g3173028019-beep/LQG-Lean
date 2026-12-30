import LQG.Continuum.HanPeakCompactFrames
/-! Noncompact tightness mechanism at the level of the actual seven
Lorentz frames per site. Small radial wedges on the connected incidence
graph place *every* pinned original frame in a fixed compact double tube.
No global choice of polar decomposition is needed. -/
noncomputable section
open Set Real
open scoped Pointwise
namespace LQG.Continuum.Pocket
open CubeStar HanPolar BoostRadial BoostJet LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort LQG.Kinematics.Graph
def tube:Set Frame:={G|∃(u v:SU2)(r:ℝ),r∈Icc (-1:ℝ) 1 ∧ G=embed u*cartanFrame r*embed v}
theorem tube_compact:IsCompact tube:=by
  let F(p:SU2×ℝ×SU2):=embed p.1*cartanFrame p.2.1*embed p.2.2
  have c:Continuous cartanFrame:=by
    apply Continuous.subtype_mk;apply continuous_pi;intro i;apply continuous_pi;intro j
    fin_cases i <;> fin_cases j <;> dsimp [cartanFrame] <;> fun_prop
  have f:Continuous F:=((compact_embed_cont.comp continuous_fst).mul (c.comp (continuous_fst.comp continuous_snd))).mul
    (compact_embed_cont.comp (continuous_snd.comp continuous_snd))
  have e:tube=F '' ((univ:Set SU2) ×ˢ (Icc (-1:ℝ) 1 ×ˢ (univ:Set SU2))):=by
    ext G;constructor
    · rintro ⟨u,v,r,hr,eq⟩;exact ⟨(u,r,v),⟨mem_univ _,hr,mem_univ _⟩,eq.symm⟩
    · rintro ⟨⟨u,r,v⟩,H,rfl⟩;exact ⟨u,v,r,H.2.1,rfl⟩
  rw [e];exact (isCompact_univ.prod (isCompact_Icc.prod isCompact_univ)).image f
theorem tube_unit:(1:Frame)∈tube:=⟨1,1,0,by constructor <;>norm_num,by simp [cartan_zero]⟩
theorem tube_inv {G:Frame}(h:G∈tube):G⁻¹∈tube:=by
  obtain ⟨u,v,r,hr,E⟩:=h
  refine ⟨v⁻¹,u⁻¹,-r,⟨by linarith [hr.2],by linarith [hr.1]⟩,?_⟩
  simp [E,_root_.mul_inv_rev,cartan_inv,mul_assoc,Edge.embed]
theorem bounded_in_tube {G:Frame}(h:rDist G ≤ 1):G∈tube:=by
  obtain ⟨u,v,E⟩:=exists_positive_cartan G
  exact ⟨u,v,rDist G,⟨(by linarith [arcosh_nonneg (coshDist_at_least_one G)] : -1 ≤ Real.arcosh (coshDist G)),h⟩,E⟩
variable {V:Type*}[Fintype V][AddCommGroup V]
def box (V:Type*):Set (CubeStar.Field V):=Set.univ.pi fun _:V=>Set.univ.pi fun _:Fin 7=>tube*tube
theorem box_compact:IsCompact (box V):=isCompact_univ_pi fun _=>isCompact_univ_pi fun _=>tube_compact.mul tube_compact
theorem wedge_to_box (δ:Axis→V)(X:CubeStar.Field V)
 (h:∀v d k,rDist (unrotated δ v d k X) ≤ 1):X∈box V:=by
  have w(v:V)(d:Plane)(k:Fin 4):((pinned X v (corner d k).1)⁻¹*pinned X v (corner d k).2)∈tube:=by
    have e:=tube_inv (bounded_in_tube (h (v-siteStep δ d k) d k))
    simpa only [unrotated,inv_inv,cornerFn,G,pinned,sub_add_cancel] using e
  have a(v:V){i j:Half}(e:adjacent i j):(pinned X v i)⁻¹*pinned X v j∈tube:=by
    obtain ⟨d,k,q|q⟩:=e
    · have H:=w v d k;rw [q] at H;exact H
    · have H:=tube_inv (w v d k);rw [q] at H;simpa using H
  intro v _ j _
  have u:pinned X v 0=1:=rfl
  change pinned X v j.succ∈tube*tube
  rcases pinned_paths j.succ with q|q|⟨q,s⟩
  · rw [q,u];exact Set.mem_mul.mpr ⟨1,tube_unit,1,tube_unit,one_mul 1⟩
  · have x:=a v q;rw [u,inv_one,one_mul] at x
    exact Set.mem_mul.mpr ⟨1,tube_unit,_,x,one_mul _⟩
  · have x:=a v q;rw [u,inv_one,one_mul] at x
    exact Set.mem_mul.mpr ⟨_,x,_,a v s,by group⟩
#print axioms tube_compact
#print axioms wedge_to_box
end LQG.Continuum.Pocket
