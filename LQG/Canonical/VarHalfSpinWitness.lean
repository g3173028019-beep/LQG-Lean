import LQG.Canonical.VarGaussVolume
import LQG.Canonical.VarVertexNorm
import LQG.Geometry.HalfSpinActual

/-! No unspecified volume eigenstate or eigenvalue remains for the central
spin-½ star. The RS convention here is explicitly the graph-projective
Lewandowski square-root-of-sum convention (gr-qc/9602035, equations 8–9).
The overall density normalization a and physical flux unit κ are retained.
Both are positive free units, not solutions of a matching condition. -/
namespace LQG.Canonical.VarTetra.Realized
noncomputable section
open Filter Topology Matrix
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FourVolumeRegularizations LQG.Geometry.HalfSpinActual
open RSInverse VertexNorm
def root3 : ℝ:=Real.sqrt 3
def r : ℝ:=root3/4
theorem root3_positive:0<root3:=Real.sqrt_pos.mpr (by norm_num)
theorem rpos:0<r:=div_pos root3_positive (by norm_num)
def state:B→ℂ:=normalize (eigenstate (root3:ℂ))
theorem admissible:state≠0 ∧ mag state=4 ∧ gauss (geomLegs n) state:=
  ⟨magnetic_nonzero (eigenstate_nonzero _),convention (eigenstate_nonzero _),
   preserves_gauss _ (eigenstate_gauss _)⟩
theorem state_grasp:g012 n*ᵥstate=(r:ℂ) •state:=by
  apply preserves
  exact eigenstate_grasp root3 (Real.sq_sqrt (by norm_num))
def volume (κ:ℝ):ℝ:=Real.sqrt (κ^3*root3/8)
theorem volume_pos {κ:ℝ} (hk:0<κ):0<volume κ:=by unfold volume;have:=root3_positive;positivity
theorem identity (κ:ℝ):Real.sqrt (κ^3*(4*|r|)/8)=volume κ:=by
  rw [abs_of_pos rpos];unfold volume r;ring_nf
theorem rs_volume (κ:ℝ):RSvolume κ n*ᵥstate=(volume κ:ℂ) •state:=by
  simpa only [identity] using RS_four_eigen κ n state r admissible.2.2 state_grasp
theorem finite_regulator (κ a:ℝ):
    Tendsto (fun t=>regulated a t (RSvolume κ n) (herm κ n)*ᵥstate) (𝓝[>] 0)
      (𝓝 ((invCoeff a (volume κ):ℂ) •state)):=by
  simpa only [identity] using inverse_regulated a κ n state r admissible.2.2 state_grasp
theorem local_euclidean_match {κ a:ℝ} (hk:0<κ) (ha:0<a):
    let l:=invCoeff a (volume κ)
    (∀ᶠ e in 𝓝[>] (0:ℝ),Tendsto (witness l e) (𝓝[>] 0) (𝓝 (profile l e))) ∧
    Tendsto (profile l) (𝓝[>] 0) (𝓝 (answer l)) ∧
    (∀e:ℝ,e≠0→(answer l:ℂ)=Complex.I*electric l e) ∧ 0<answer l:=
  nonzero_match (mul_pos ha (inv_pos.mpr (power_pos (volume_pos hk)))).ne'
theorem al_volume {e:ℝ} (he:0<e) (i:E) (κ:ℝ):
    Vop κ n edge*ᵥstate=(shape κ (4*r):ℂ) •state ∧
    Vop κ n (child e i)*ᵥstate=(shape κ (2*r):ℂ) •state:=
  ALCones.volume_ratio he i n state r κ (four_triples n state r admissible.2.2 state_grasp)
/-- All four triples of this other embedding are noncoplanar. Their
orientation signs nevertheless cancel in AL, not in RS. -/
theorem zero_vs_positive {κ:ℝ} (hk:0<κ):
    Vop κ n zeroEmbedding*ᵥstate=0 ∧ RSvolume κ n*ᵥstate=(volume κ:ℂ) •state ∧
    RSvolume κ n*ᵥstate≠0:=by
  refine ⟨AL_zero_embedding κ n state admissible.2.2,rs_volume κ,?_⟩
  rw [rs_volume]
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (volume_pos hk).ne') admissible.1
#print axioms zero_vs_positive
#print axioms admissible
#print axioms rs_volume
#print axioms finite_regulator
#print axioms local_euclidean_match
#print axioms al_volume
end
end LQG.Canonical.VarTetra.Realized
