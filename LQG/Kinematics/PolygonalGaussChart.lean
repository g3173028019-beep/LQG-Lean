import LQG.Kinematics.PolygonalHilbert
import LQG.Kinematics.NonseparableGauss
import Mathlib.Analysis.InnerProductSpace.Adjoint
/-! A finite polygonal chart remembers the actual spatial vertices (shared
points on different lines are not independent gauge sites). Every finite
vertex rotation extends to a pointwise spatial gauge. Its Haar chart
isometry therefore intertwines the actions; its adjoint takes all invariant
continuum states to actual Gauss states of the chart. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL
open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false

def nodeSet (J : Finset Segment) : Finset Point :=
  Finset.univ.image (fun t : Atoms J=>((canonicalGrid J).segment t).1) ∪
  Finset.univ.image (fun t : Atoms J=>((canonicalGrid J).segment t).2)

def chart (J : Finset Segment) : Graph (nodeSet J) (Atoms J) where
  source t := ⟨((canonicalGrid J).segment t).1,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)⟩
  target t := ⟨((canonicalGrid J).segment t).2,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)⟩

def gaugeExtension {J : Finset Segment} (h : nodeSet J→SU2) (p:Point) : SU2 :=
  if hp:p∈nodeSet J then h ⟨p,hp⟩ else 1

theorem extension_at {J : Finset Segment} (h : nodeSet J→SU2) :
    (fun p : nodeSet J => gaugeExtension h p.val)=h := by funext p; simp [gaugeExtension,p.property]

theorem chart_intertwines (J : Finset Segment) (g : Point→SU2) (v : Space (Atoms J)) :
    Wilson.spatialGauge g (finitePull J v) = finitePull J ((chart J).gaugeL2 (fun p=>g p.val) v) := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v) =
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  rw [← Lp.compMeasurePreserving_comp_apply,← Lp.compMeasurePreserving_comp_apply]
  rfl

def chartAdj (J : Finset Segment) := ContinuousLinearMap.adjoint (finitePull J).toContinuousLinearMap
theorem chartAdj_inner (J : Finset Segment) (u : Space (Atoms J)) (v : GlobalH) :
    inner ℂ u (chartAdj J v) = inner ℂ (finitePull J u) v :=
  (finitePull J).toContinuousLinearMap.adjoint_inner_right u v

theorem finite_to_invariant (J : Finset Segment) {v : Space (Atoms J)} (h:v∈(chart J).gaussSpace) :
    finitePull J v ∈ Wilson.fixedSpace := by
  intro g
  rw [chart_intertwines]; exact congrArg (finitePull J) (h _)

theorem invariant_to_finite (J : Finset Segment) {v : GlobalH} (hv : v∈Wilson.fixedSpace) :
    chartAdj J v ∈ (chart J).gaussSpace := by
  intro h
  let g := gaugeExtension h
  have eq := extension_at h
  let U := (chart J).gaugeL2 h
  let w := chartAdj J v
  have inter : Wilson.spatialGauge g (finitePull J w)=finitePull J (U w) := by
    rw [chart_intertwines,eq]
  have ineq : inner ℂ (U w) w=inner ℂ w w := by
    calc
      _ = inner ℂ (finitePull J (U w)) v := chartAdj_inner _ _ _
      _ = inner ℂ (Wilson.spatialGauge g (finitePull J w)) (Wilson.spatialGauge g v) :=
        congrArg₂ (inner ℂ) inter.symm (hv g).symm
      _ = inner ℂ (finitePull J w) v := (Wilson.spatialGauge g).inner_map_map _ _
      _ = inner ℂ w w := (chartAdj_inner _ _ _).symm
  have z : ‖U w - w‖^2 = 0 := by
    rw [norm_sub_sq (𝕜:=ℂ),ineq,U.norm_map,inner_self_eq_norm_sq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero z))

#print axioms chart_intertwines
#print axioms invariant_to_finite
end LQG.Kinematics.Graph.PL
