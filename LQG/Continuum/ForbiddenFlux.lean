import LQG.Continuum.FluxFrustration
import LQG.Continuum.MovingCenterWindow
import LQG.Continuum.VortexProbability
/-! The measured nonorthogonal flux event is controlled by one
off-center plaquette in a quantitative shrinking window. It follows
from compact four-cycle frustration, exact SU(2) half-trace geometry and
the lattice rectangular error theorem. -/
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube LQG.Continuum.MatrixClass
def forbidden (l:ℕ):Set (Config l):={U|fluxPf (asLinks U)≠0}
theorem phase_mark (g:SU2):phase (bitCount (negative g):F)=LQG.Continuum.Cube.center (negative g):=by
  cases negative g <;> simp [bitCount,LQG.Continuum.Cube.center]
theorem error_sq {l:ℕ} (U:Assignment l) (x:Lattice l) (i j:Dir):
    faceError U x i j^2=2*(1-|su2HalfTr (evaluate U x i j)|):=by
  unfold faceError bitFace;rw [phase_mark,center_radius_sq]

theorem forbidden_subset:∃c:ℝ,0<c ∧ c≤1/51 ∧ ∀l:ℕ,forbidden l ⊆ defect l (movingCut l c):=by
  obtain ⟨κ,hκ,hgap⟩:=uniform_flux_gap
  let c:=min (κ^2/288) (1/51:ℝ)
  have hc:0<c:=lt_min (by positivity) (by norm_num)
  refine ⟨c,hc,min_le_right _ _,?_⟩
  intro l U hu;by_contra hd
  let s:ℝ:=(l:ℝ)+1
  have hs:0<s:=by unfold s;positivity
  let r:=κ/(12*s^2)
  have hr:0≤r:=by unfold r;positivity
  have hV:(volumeSites l:ℝ)=s^4:=by simp [volumeSites,s]
  have bound (x:Lattice l) (i j:Dir) (hij:i<j):faceError (asLinks U) x i j ≤ r:=by
    obtain ⟨p,hp⟩:=oriented_planes i j hij
    have hf:¬ |su2HalfTr (faceAt U (x,p))| ≤ movingCut l c:=fun hh=>hd (mem_iUnion.mpr ⟨(x,p),hh⟩)
    have hx:1-c/(s^4) < |su2HalfTr (evaluate (asLinks U) x i j)|:=by
      simpa [movingCut,hV,faceAt,hp] using lt_of_not_ge hf
    have ge:2*c/s^4 ≤ κ^2/144/s^4:=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hcc:c ≤ κ^2/288:=min_le_left _ _
      linarith only [hcc]
    have rr:r^2=κ^2/144/s^4:=by unfold r;field_simp [hs.ne'];ring
    have hnon:0 ≤ faceError (asLinks U) x i j:=by unfold faceError opdist;exact norm_nonneg _
    apply (sq_le_sq₀ hnon hr).mp
    rw [error_sq,rr]
    apply le_trans _ ge
    have hspl:2*c/s^4=2*(c/s^4):=by ring
    rw [hspl];linarith only [hx]
  have hg:κ ≤ 6*s^2*r:=hgap l (asLinks U) r hu bound
  have he:6*s^2*r=κ/2:=by unfold r;field_simp [hs.ne'];ring
  rw [he] at hg;linarith
#print axioms forbidden_subset
end LQG.Continuum.Sheet.Twist
