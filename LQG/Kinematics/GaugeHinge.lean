import LQG.Kinematics.HingeAutomorphism
import LQG.Kinematics.NonseparableGauss
/-! The kinked-path spatial pullback intertwines the actual local gauge
actions and hence acts unitarily on the complete Gauss-fixed PL Hilbert
space. The gauge at a new internal kink cancels even before the AL quotient. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Hinge.Bend
open MeasureTheory Surface
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {n : Plane} (B : Hinge.Bend n)

theorem word_gauge (g:Point→SU2) (a:Segment→SU2) :
    B.word (segments.gauge g a)=segments.gauge (g ∘ B.points) (B.word a) := by
  funext s; rcases s with ⟨x,y⟩
  by_cases hx:0<n x <;> by_cases hy:0<n y <;>
    simp [word,Graph.gauge,segments,points,hx,hy,mul_assoc]

theorem gauge_natural (g:Point→SU2) (v:GlobalH) :
    Wilson.spatialGauge g (B.U v)=B.U (Wilson.spatialGauge (g ∘ B.points) v) := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  simp only [←Lp.compMeasurePreserving_comp_apply]
  have eq : B.word ∘ segments.gauge g=segments.gauge (g ∘ B.points) ∘ B.word := funext (B.word_gauge g)
  have repl {f k:(Segment→SU2)→Segment→SU2} (hf:MeasurePreserving f law law)
      (hk:MeasurePreserving k law law) (e:f=k) :
      Lp.compMeasurePreserving f hf v=Lp.compMeasurePreserving k hk v := by subst k; rfl
  exact repl _ _ eq

theorem preserves_gauss {v:GlobalH} (h:v∈Wilson.fixedSpace) : B.U v∈Wilson.fixedSpace := by
  intro g; rw [B.gauge_natural]; exact congrArg (fun w=>B.U w) (h (g ∘ B.points))

def gaussU : Wilson.fixedSpace →ₗᵢ[ℂ] Wilson.fixedSpace where
  toFun v:=⟨B.U v,B.preserves_gauss v.property⟩
  map_add' u v:=Subtype.ext (map_add _ _ _)
  map_smul' z u:=Subtype.ext (map_smul _ _ _)
  norm_map' v:=B.U.norm_map v
def gaussUnitary : Wilson.fixedSpace ≃ₗᵢ[ℂ] Wilson.fixedSpace :=
  LinearIsometryEquiv.ofSurjective B.gaussU (fun v=>⟨B.inverse.gaussU v,Subtype.ext (B.pull_inverse v)⟩)

#print axioms word_gauge
#print axioms gaussUnitary
end LQG.Kinematics.Graph.PL.Hinge.Bend
