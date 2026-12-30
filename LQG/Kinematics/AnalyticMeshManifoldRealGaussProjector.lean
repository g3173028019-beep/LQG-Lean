import LQG.Kinematics.AnalyticMeshManifoldRealGaussLaw
import LQG.Kinematics.AnalyticMeshManifoldRealArcMarginals
import LQG.Kinematics.GaussHilbert
/-! Pinned Mathlib. Full spatial Gauss projector on each finite analytic
cylinder, using only Haar on the finitely many physical endpoints. The
query arcs may intersect or overlap: their joint distribution is *not*
silently replaced by a product in this argument. Arbitrary assignments
on those endpoints extend by the identity to global generalized gauges.
No integral over an uncountable-dimensional gauge group is necessary. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.GlobalWilson
open Set MeasureTheory
open scoped InnerProductSpace
open LQG.Kinematics.AnalyticMesh.ManifoldReal
open ArcMarginals (packet inc)
attribute [local instance] Classical.decEq Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
def ends (J:Finset (Arc M)):Finset M:=
 (Finset.univ.image (fun i:J=>i.val.path 0))∪(Finset.univ.image (fun i:J=>i.val.path 1))
def graph (J:Finset (Arc M)):Graph (ends J) J where
 source i:=⟨i.val.path 0,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
 target i:=⟨i.val.path 1,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
def restr (J:Finset (Arc M))(g:M→SU2)(i:ends J):SU2:=(g i.val)⁻¹
def extend (J:Finset (Arc M))(b:ends J→SU2)(v:M):SU2:=if q:v∈ends J then (b ⟨v,q⟩)⁻¹ else 1
theorem exact_extend (J:Finset (Arc M))(h:ends J→SU2):restr J (extend J h)=h:=by
 funext i;simp [restr,extend]
def packed (J:Finset (Arc M)):C(J→SU2,ℂ)→L[ℂ]Gauss.Hilbert M:=
 (inc J).toContinuousLinearMap.comp (ContinuousMap.toLp 2 (chart J).law ℂ)
theorem represents (J:Finset (Arc M))(f:C(J→SU2,ℂ)):
 ⇑(packet J f)=ᵐ[law] f∘J.restrict:=
 (Lp.coeFn_compMeasurePreserving _ (actual_marginals J)).trans ((actual_marginals J).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) _ f))
theorem equivariant (J:Finset (Arc M))(g:M→SU2)(f:C(J→SU2,ℂ)):
 Gauss.U g (packet J f)=packet J ((graph J).orbit f (restr J g)):=by
 apply Lp.ext
 let m:=Gauss.preserves (fun v=>(g v)⁻¹)
 filter_upwards [Lp.coeFn_compMeasurePreserving (packet J f) m,m.quasiMeasurePreserving.ae_eq_comp (represents J f),represents J ((graph J).orbit f (restr J g))] with x hu hx hv
 exact hu.trans (hx.trans hv.symm)
def fixed:Submodule ℂ (Gauss.Hilbert M) where
 carrier:={u|∀g:M→SU2,Gauss.U g u=u}
 zero_mem' _:=map_zero _
 add_mem' {x y} hx hy g:=by rw [map_add,hx,hy]
 smul_mem' z x hx g:=by rw [map_smul,hx]
theorem closed_fixed:IsClosed (fixed (M:=M):Set (Gauss.Hilbert M)):=by
 have eq:(fixed (M:=M):Set (Gauss.Hilbert M))=⋂g:M→SU2,{x|Gauss.U g x=x}:=by ext x;simp [fixed]
 rw [eq];exact isClosed_iInter (fun g=>isClosed_eq (Gauss.U g).continuous continuous_id)
instance:CompleteSpace (fixed (M:=M)):=closed_fixed.completeSpace_coe
theorem invariant_packet (J:Finset (Arc M))(f:C(J→SU2,ℂ))(h:(graph J).GaugeInvariant f):packet J f∈fixed:=by
 intro g;rw [equivariant];apply congrArg (packet J);apply ContinuousMap.ext;intro x;exact h x _
theorem project (J:Finset (Arc M))(f:C(J→SU2,ℂ)):
 fixed.starProjection (packet J f)=packet J ((graph J).gaussMean f):=by
 apply Submodule.eq_starProjection_of_mem_orthogonal (invariant_packet _ _ ((graph J).gaussMean_invariant f))
 rw [Submodule.mem_orthogonal];intro x hx;rw [inner_sub_right,sub_eq_zero]
 have fixedInner (h:ends J→SU2):inner ℂ x (packet J ((graph J).orbit f h))=inner ℂ x (packet J f):=by
   let g:=extend J h
   have act:=equivariant J g f;rw [show restr J g=h from exact_extend J h] at act
   have inv:Gauss.U g x=x:=hx g
   exact (congrArg₂ (inner ℂ) inv.symm act.symm).trans ((Gauss.U g).inner_map_map _ _)
 rw [(graph J).gauss_bochner]
 let L:=(innerSL ℂ x).comp (packed J)
 have H:=L.integral_comp_comm (μ:=graphHaar (ends J)) (((graph J).orbit f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
 change inner ℂ x (packet J f)=L (∫g,(graph J).orbit f g ∂graphHaar (ends J))
 rw [←H];change _=∫g,inner ℂ x (packet J ((graph J).orbit f g)) ∂graphHaar (ends J)
 simp_rw [fixedInner];simp
#print axioms project
end LQG.Kinematics.Graph.ManifoldAL.GlobalWilson
