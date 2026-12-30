import LQG.Kinematics.HaarHopfUniformLaw
import LQG.Kinematics.UnresolvedWilsonPolarNormalForm
/-! The full probability law of the kicked fundamental Wilson
observable conditioned on the original coarse holonomy. It is the
affine image of ordinary uniform measure on [0,1], including the
collapsed (central) endpoint law. An exact statement for every test
function, not reconstruction from the first two moments alone. -/
noncomputable section
namespace LQG.Kinematics.Graph.WilsonMatrix.HiddenLink
open LQG.Kinematics.PetalOrientation Tetra MeasureTheory
theorem polar_transfer (g:SU2):polar (quaternion g)=radial g:=by
  simp [polar,quaternion,code,codeM,radial,Complex.normSq_apply];ring
theorem from_quaternion (g:SU2):fromUnit (quaternion g).val (quaternion g).property=g:=by
  apply Subtype.ext;exact unitary_shape g
theorem quaternion_inv (g:SU2):quaternion g⁻¹=(quaternion g)⁻¹:=Subtype.ext (code_inv g)
theorem hidden_conditional_law (k m:SU2):
    ∃l r:ℝ,l*l=(code k).v.dot (code k).v ∧ r*r=(code m).v.dot (code m).v ∧
      ∀(f:ℝ→ℝ),Continuous f→
        (∫x:SU2,f (measured k m x) ∂H)=
        ∫t in (0:ℝ)..1,f (midpoint (quaternion k) (quaternion m)-2*l*r*(2*t-1)):=by
  obtain ⟨l,r,g,h,hl,hr,word⟩:=affine_polar (quaternion k) (quaternion m)
  refine ⟨l,r,hl,hr,?_⟩;intro f cf
  let L:=fromUnit h.val h.property
  let R:=fromUnit g.val g.property
  let F:=fun t=>f (midpoint (quaternion k) (quaternion m)-2*l*r*(2*t-1))
  have qL:quaternion L=h:=Subtype.ext (fromUnit_code ..)
  have qR:quaternion R=g:=Subtype.ext (fromUnit_code ..)
  have eq (x:SU2):f (measured k m x)=F (radial (L*x*R⁻¹)):=by
    rw [measured_probe,word];unfold F
    rw [←polar_transfer,spin_mul,spin_mul,quaternion_inv,qL,qR]
  calc _=∫x:SU2,F (radial (L*x*R⁻¹)) ∂H:=integral_congr_ae (Filter.Eventually.of_forall eq)
       _=∫x:SU2,F (radial x) ∂H:=by
         rw [integral_mul_left_eq_self (μ:=H) (fun z:SU2=>F (radial (z*R⁻¹))) L]
         exact integral_mul_right_eq_self (μ:=H) (fun z:SU2=>F (radial z)) _
       _=_:=radial_uniform F (cf.comp (by fun_prop))
#print axioms hidden_conditional_law
end LQG.Kinematics.Graph.WilsonMatrix.HiddenLink
