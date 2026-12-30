import LQG.Kinematics.SpatialFourContactStabilizer
import LQG.Kinematics.TorusKnotRealFlux
import Mathlib.Topology.Order.IntermediateValue
/-! Over the real numbers the upper-bound IVT tests follow from
continuity of the ambient map in all of 3-space: the knot phase
inverse is an explicit continuous Cartesian expression on the knot.
Thus the image on the four marked vertices of EVERY spatial
homeomorphism preserving the two labelled supports is D4, and all
eight restrictions are already realized by rational diffeomorphisms.
Not a statement about the pointwise stabilizer away from the graph. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.ImplicitKnot.RealKnotD4
open Trefoil Trefoil.TorusKnot Trefoil.TorusKnot.Intersection Trefoil.TorusKnot.Intersection.Four
open Four.Arcs RationalContacts Set
set_option backward.isDefEq.respectTransparency false
private theorem ivt {f:ℝ→ℝ} (c:Continuous f):crosses f:=by
  intro h
  rcases mul_neg_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩
  · obtain ⟨t,ht,eq⟩:=intermediate_value_Icc' (show (0:ℝ)≤1 by norm_num) c.continuousOn
      (show (0:ℝ)∈Icc (f 1) (f 0) from ⟨b.le,a.le⟩)
    exact ⟨t,ht.1,ht.2,eq⟩
  · obtain ⟨t,ht,eq⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) c.continuousOn
      (show (0:ℝ)∈Icc (f 0) (f 1) from ⟨a.le,b.le⟩)
    exact ⟨t,ht.1,ht.2,eq⟩
private theorem arc_smooth {l r:ℝ} (h:Radii l r) (j:Mark):
    Continuous (fun t:ℝ=>spacePoint A l r (arc j t)):=by
  have c:rationalPhase (R:=ℝ) base:=entry_rational false
  have ph:rationalPhase (arc (R:=ℝ) j):=
    (RZ.prod (a:=fun _:ℝ=>(phase (R:=ℝ) j).val)
      ⟨Rational.const _ (by norm_num),Rational.const _ (by norm_num)⟩ c)
  obtain ⟨x,y,z⟩:=spatial_rational h A ph
  exact (TorusFlux.smooth_rat x).continuous.prodMk
    ((TorusFlux.smooth_rat y).continuous.prodMk (TorusFlux.smooth_rat z).continuous)
private theorem phase_cont (l r:ℝ):
    Continuous (fun p:Space ℝ=>(readPhase l r p).re) ∧ Continuous (fun p:Space ℝ=>(readPhase l r p).im):=by
  have pos (p:Space ℝ):den p≠0:=(positive_den p).ne'
  have inv:Continuous (fun p:Space ℝ=>(den p)⁻¹):=by
    apply Continuous.inv₀ _ pos;unfold den spatialNorm;fun_prop
  constructor <;> dsimp [readPhase,Trefoil.decode,unproject,znum,wnum,Z.mul,Z.bar,Z.scale] <;> fun_prop (disch:=assumption)
theorem induced_iv {l r:ℝ} (h:Radii l r) (F:Space ℝ→Space ℝ) (cf:Continuous F) (kp:keeps l r F):
    IV (inducedPhase h F kp):=by
  intro j
  have c:=cf.comp (arc_smooth h j)
  have re:Continuous (fun t=>((inducedPhase h F kp) (arc j t)).val.re):=by
    simpa only [computed,Function.comp_apply] using (phase_cont l r).1.comp c
  have im:Continuous (fun t=>((inducedPhase h F kp) (arc j t)).val.im):=by
    simpa only [computed,Function.comp_apply] using (phase_cont l r).2.comp c
  exact ⟨ivt re,ivt im⟩
theorem homeomorphism_image {l r:ℝ} (h:Radii l r) (F:Space ℝ ≃ₜ Space ℝ)
    (kp:keeps l r F) (kg:keeps l r F.symm):
    (∃s:DeckStabilizer.Sense,actionOn h F kp=DeckStabilizer.image s (actionOn h F kp .E)) ∧
      realized l r (actionOn h F kp):=
  actual_image h F kp F.symm kg F.symm_apply_apply F.apply_symm_apply (induced_iv h F F.continuous kp)
#print axioms induced_iv
#print axioms homeomorphism_image
end LQG.Kinematics.Graph.AnalyticLines.ImplicitKnot.RealKnotD4
