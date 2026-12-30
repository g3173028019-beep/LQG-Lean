import LQG.Kinematics.AnalyticMeshRealKolmogorovAL
import LQG.Kinematics.AnalyticMeshFluxSelectedVacuum
import LQG.Kinematics.AnalyticMeshMatrixHaar
import LQG.Geometry.AxisSurjective
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Pinned Mathlib bridge: actual smooth compactly supported Lie algebra
fields on the plane, computed on arbitrary locally analytic embeddings.
The smearing is *smooth*, not a putative compactly supported analytic
function. No global analytic left inverse or global implicit curve. -/
noncomputable section
namespace LQG.Kinematics.Graph.GeneralAnalyticAL
open Filter Set MeasureTheory SpinAxis
open scoped Topology
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.RealEdges
open LQG.Kinematics.Polymer.Tetra
open WilsonMatrix WilsonMatrix.HiddenLink
abbrev XYZ:=ℝ×(ℝ×ℝ)
def boxSet (r:ℝ)(p:V ℝ):Set XYZ:=Ioo (p.x-r) (p.x+r) ×ˢ (Ioo (p.y-r) (p.y+r) ×ˢ Ioo (p.z-r) (p.z+r))
private theorem within_box (r:ℝ)(p q:V ℝ):spacePoint q∈boxSet r p ↔ box r p q:=Iff.rfl
private theorem starts_box {r:ℝ}(h:0<r)(p:V ℝ):boxSet r p∈𝓝 (spacePoint p):=by
 apply (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
 change (p.x-r<p.x ∧ p.x<p.x+r) ∧ (p.y-r<p.y ∧ p.y<p.y+r) ∧ (p.z-r<p.z ∧ p.z<p.z+r)
 exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
structure LocalField where
 axis:Direction
 scalar:XYZ→ℝ
 smooth:ContDiff ℝ (⊤:ℕ∞) scalar
 compact:HasCompactSupport scalar
def LocalField.K (x:LocalField)(p:V ℝ):QSpin:=quaternion (curve x.axis (x.scalar (spacePoint p)))
def smoothPulses {ps:List (Input ℝ)}{D:Chart ps}{a:Occurrence D}{t:ℝ}(d:PrivateDisk D a t):AdmittedPulses d where
 allowed K:=∃x:LocalField,K=x.K
 realize k _:=by
   let p:=a.path.path t
   obtain ⟨axis,θ,turn⟩:=LQG.Geometry.AxisSurjective.exists_axis_curve (fromUnit k.val k.property)
   obtain ⟨f,cut,compact,smooth,_,one⟩:=exists_contDiff_tsupport_subset (n:=⊤) (starts_box d.positive p)
   let X:LocalField:=⟨axis,fun z=>θ*f z,contDiff_const.mul smooth,compact.mul_left (f:=fun _=>θ)⟩
   refine ⟨X.K,⟨X,rfl⟩,?_,?_⟩
   · intro z away
     have n:spacePoint z∉tsupport f:=fun mem=>away ((within_box ..).1 (cut mem))
     have van:=image_eq_zero_of_notMem_tsupport n
     change quaternion (curve axis (θ*f (spacePoint z)))=1
     rw [van,mul_zero,curve_zero,quat_one]
   · change quaternion (curve axis (θ*f (spacePoint p)))=k
     rw [one,mul_one,←turn];exact Subtype.ext (fromUnit_code ..)
private theorem dist_open {r t s:ℝ}:near r t s ↔ dist s t<r:=by
 rw [Real.dist_eq,abs_lt];unfold near;constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
theorem true_difference_limit {f:ℝ→ℝ}{d t:ℝ}(der:HasDerivAt f d t):differenceLimit f t d:=by
 intro e ep
 have A:∀ᶠ s in 𝓝[≠] t,dist (slope f t s) d<e:=der.tendsto_slope.eventually (Metric.ball_mem_nhds d ep)
 rw [eventually_nhdsWithin_iff] at A
 obtain ⟨r,rp,all⟩:=Metric.eventually_nhds_iff.mp A
 refine ⟨r,rp,?_⟩;intro s h ne
 exact ⟨slope f t s,dist_open.mpr (all (dist_open.mp h) (by simpa using ne)),by simpa only [vsub_eq_sub,smul_eq_mul] using (sub_smul_slope f t s).symm⟩
theorem edge_regular (e:RealEdges.Edge)(t:ℝ)(hit:segment t):regularPathAt e.path t:=by
 obtain ⟨x,y,z⟩:=e.extendsAcross t hit
 rcases e.immersion t hit with p|q|r
 · exact ⟨.x,_,p,true_difference_limit x.hasStrictDerivAt.hasDerivAt⟩
 · exact ⟨.y,_,q,true_difference_limit y.hasStrictDerivAt.hasDerivAt⟩
 · exact ⟨.z,_,r,true_difference_limit z.hasStrictDerivAt.hasDerivAt⟩
def fluxHaar:TestHaar ℝ ℂ where
 toHaarDomain:=AnalyticMeshHaar.matrixHaar
 flipTests:=by
   intro f hf
   change Continuous (fun g:SU2=>f (quaternion g)⁻¹)
   simpa only [Function.comp_apply,quaternion_inv] using hf.comp (continuous_inv:Continuous (Inv.inv:SU2→SU2))
#print axioms smoothPulses
#print axioms edge_regular
end LQG.Kinematics.Graph.GeneralAnalyticAL
