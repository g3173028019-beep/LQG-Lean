import LQG.Kinematics.FlagSpinCoordinates
import LQG.Kinematics.AtlasSymmetryRepresentation
/-! The whole spatial group acts by an actual, unweighted permutation of
normalized magnetic basis vectors on physical flags. It intertwines the
observed AL representation, including its Gauss-invariant sector. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.FlagPW
open PL MeasureTheory
open Symmetry (G)
set_option backward.isDefEq.respectTransparency false
def move (F:G) (m:Mode):Mode:=m.embDomain (Symmetry.flagEquiv F).toEmbedding
theorem move_at (F:G) (m:Mode) (i:Inc):move F m (Symmetry.incident F i)=m i:=Finsupp.embDomain_apply_self _ m i
instance:MulAction G Mode where
  smul:=move
  one_smul m:=by ext i;change move 1 m i=m i;rw [←Symmetry.incident_one i,move_at,Symmetry.incident_one]
  mul_smul F K m:=by
    ext j;change move (F*K) m j=move F (move K m) j;obtain ⟨i,eq⟩:=(Symmetry.flagEquiv (F*K)).surjective j;change Symmetry.incident (F*K) i=j at eq
    rw [←eq,move_at,←Symmetry.incident_mul,move_at,move_at]
theorem value_moved (F:G) (m:Mode) (w:Fresh.Bank):value (F•m) w=value m (Symmetry.frame F w):=by
  let e:Inc↪Inc:=(Symmetry.flagEquiv F).toEmbedding
  change value (Finsupp.embDomain e m) w=_
  simp only [value,Finsupp.support_embDomain,Finset.prod_map,Finsupp.embDomain_apply_self,Symmetry.frame,Function.comp_apply];rfl
def bankU (F:G):BankH→ₗᵢ[ℂ]BankH:=Lp.compMeasurePreservingₗᵢ ℂ _ (Symmetry.frame_law F)
theorem permutation (F:G) (m:Mode):bankU F (basis m)=basis (F•m):=by
  let p:=Symmetry.frame_law F
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (basis m) p,p.quasiMeasurePreserving.ae_eq_comp (rep m),rep (F•m)] with w hx hy hz
  exact hx.trans (hy.trans ((value_moved F m w).symm.trans hz.symm))
theorem test_equivariant (F:G) (v:Hilbert):test (Symmetry.U F v)=bankU F (test v):=by
  apply Lp.ext
  let o:=observe_law;let b:=Symmetry.frame_law F;let a:=Symmetry.law F
  have h1:=Lp.coeFn_compMeasurePreserving (Symmetry.U F v) o
  have h2:=o.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v a)
  have h3:=Lp.coeFn_compMeasurePreserving (test v) b
  have h4:=b.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v o)
  filter_upwards [h1,h2,h3,h4] with w h i j k
  exact h.trans (i.trans ((congrArg v (Symmetry.lift F w)).trans (k.symm.trans j.symm)))
#print axioms permutation
#print axioms test_equivariant
end LQG.Kinematics.Graph.Curved.Atlas.FlagPW

