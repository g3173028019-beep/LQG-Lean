import LQG.Continuum.HanActualBoostLocalization
/-! Exact equality conditions for the full four-dimensional Lorentzian
lattice: saturation of the measured fundamental trace in all faces forces
each of the seven independently integrated, vertex-pinned frames into SU(2).
The signed-direction graph has diameter 2; no compact gauge representative
or equality of closures is presumed. -/
noncomputable section
open Finset Real
namespace LQG.Continuum.Pocket
open CubeStar HanPolar BoostRadial BoostJet LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort LQG.Kinematics.Graph
def compactK : Subgroup Frame:=SL2C.ofSU2.range
theorem compact_of_zero {G:Frame}(h:rDist G=0):G∈compactK:=by
  obtain ⟨u,v,H⟩:=exists_positive_cartan G
  change G=embed u*cartanFrame (rDist G)*embed v at H
  rw [h,cartan_zero,mul_one] at H
  exact ⟨u*v,(map_mul SL2C.ofSU2 u v).trans H.symm⟩
def adjacent (i j:Half):Prop:=∃d:Plane,∃k:Fin 4,corner d k=(i,j) ∨ corner d k=(j,i)
instance (i j:Half):Decidable (adjacent i j):=by unfold adjacent;infer_instance
theorem pinned_paths:∀h:Half,h=0 ∨ adjacent 0 h ∨ adjacent 0 2 ∧ adjacent 2 h:=by decide
variable {V:Type*}[Fintype V][AddCommGroup V]
def peaked (δ:Axis→V)(g:ℝ)(X:CubeStar.Field V):Prop:=∀v d,|rows δ g v d X 0|=1
theorem peak_zero_rapidity {δ:Axis→V}{g:ℝ}{X:CubeStar.Field V}(h:peaked δ g X)(v:V)(d:Plane)(k:Fin 4):
 rDist (unrotated δ v d k X)=0:=by
  let R:=rDist (unrotated δ v d k X)
  have non:0 ≤ R:=arcosh_nonneg (coshDist_at_least_one _)
  by_contra nz
  have pos:0<R:=lt_of_le_of_ne non (Ne.symm nz)
  have E:X∈awayBoost δ (v,d) k R:=by change R ≤ R;exact le_rfl
  have P:=rapidity_forces δ g (v,d) k pos E
  change |rows δ g v d X 0| ≤ max (capR R) floorQ at P
  rw [h v d] at P
  exact (not_lt_of_ge P) (max_lt (cap_strict pos.ne') (by norm_num [floorQ]))
theorem corners_compact {δ:Axis→V}{g:ℝ}{X:CubeStar.Field V}(h:peaked δ g X)(u:V)(d:Plane)(k:Fin 4):
 (pinned X u (corner d k).1)⁻¹*pinned X u (corner d k).2∈compactK:=by
  have z:=compact_of_zero (peak_zero_rapidity h (u-siteStep δ d k) d k)
  have c:=compactK.inv_mem z
  simpa only [unrotated,inv_inv,cornerFn,G,pinned,sub_add_cancel] using c
theorem adjacent_compact {δ:Axis→V}{g:ℝ}{X:CubeStar.Field V}(h:peaked δ g X)(v:V){i j:Half}
 (e:adjacent i j)(a:pinned X v i∈compactK):pinned X v j∈compactK:=by
  obtain ⟨d,k,eq|eq⟩:=e
  · have c:=corners_compact h v d k;rw [eq] at c
    simpa [←mul_assoc] using compactK.mul_mem a c
  · have c:=compactK.inv_mem (corners_compact h v d k);rw [eq] at c
    simpa [←mul_assoc] using compactK.mul_mem a c
theorem all_frames_compact {δ:Axis→V}{g:ℝ}{X:CubeStar.Field V}(h:peaked δ g X)(v:V)(i:Fin 7):
 X v i∈compactK:=by
  change pinned X v i.succ∈compactK
  have unit:pinned X v 0∈compactK:=compactK.one_mem
  rcases pinned_paths i.succ with e|e|⟨e,f⟩
  · rw [e];exact unit
  · exact adjacent_compact h v e unit
  · exact adjacent_compact h v f (adjacent_compact h v e unit)
#print axioms peak_zero_rapidity
#print axioms all_frames_compact
end LQG.Continuum.Pocket
