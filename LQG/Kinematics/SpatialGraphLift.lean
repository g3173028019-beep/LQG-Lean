import LQG.Kinematics.PolygonalGaussChart
/-! Isometric lift of an actual finite straight-edge graph with distinct
supporting lines into the full polygonal AL Hilbert space. Vertex incidence
uses real spatial points. For collinear subdivisions see embedded_graph_haar. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Lift
open MeasureTheory
variable {V E:Type*} [Fintype E] (Γ:Graph V E) (p:V→Point)
def edge (e:E) : Segment := (p (Γ.source e),p (Γ.target e))
def axis (e:E) := carrier (edge Γ p e).1 (edge Γ p e).2

def grid (distinct:Function.Injective (axis Γ p)) (nz:∀e,(edge Γ p e).1≠(edge Γ p e).2) : LineGrid E where
  len _ := 1
  support := axis Γ p
  site e i := ![(edge Γ p e).1,(edge Γ p e).2] i
  injFlag := by
    rintro ⟨e,i⟩ ⟨f,j⟩ eq
    have ef:=distinct (congrArg Prod.fst eq); change e=f at ef; subst f
    have v:=congrArg Prod.snd eq
    have ij : i=j := by fin_cases i <;> fin_cases j <;> first | rfl | exact (nz e v).elim | exact (nz e v.symm).elim
    subst j; rfl
  lineEq e j := by fin_cases j; rfl

def restrict (a:Segment→SU2) (e:E) := a (edge Γ p e)
theorem faithful (distinct:Function.Injective (axis Γ p)) (nz:∀e,(edge Γ p e).1≠(edge Γ p e).2) :
    MeasurePreserving (restrict Γ p) law (graphHaar E) := by
  let G:=grid Γ p distinct nz
  let ix:E↪G.Atom := ⟨fun e=>⟨e,(0:Fin 1)⟩,fun _ _ eq=>congrArg Sigma.fst eq⟩
  exact G.select_haar ix (fun _=>false)

def lift (distinct:Function.Injective (axis Γ p)) (nz:∀e,(edge Γ p e).1≠(edge Γ p e).2) :
    Space E →ₗᵢ[ℂ] GlobalH := Lp.compMeasurePreservingₗᵢ ℂ _ (faithful Γ p distinct nz)
variable [Fintype V]
theorem lift_gauge (distinct:Function.Injective (axis Γ p)) (nz:∀e,(edge Γ p e).1≠(edge Γ p e).2)
    (g:Point→SU2) (v:Space E) :
    Wilson.spatialGauge g (lift Γ p distinct nz v)=lift Γ p distinct nz (Γ.gaugeL2 (g ∘ p) v) := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  rw [←Lp.compMeasurePreserving_comp_apply,←Lp.compMeasurePreserving_comp_apply]; rfl

theorem lift_fixed (distinct:Function.Injective (axis Γ p)) (nz:∀e,(edge Γ p e).1≠(edge Γ p e).2) (v:Γ.gaussSpace) :
    lift Γ p distinct nz v.val∈Wilson.fixedSpace := by
  intro g; rw [lift_gauge,v.property]

#print axioms faithful
#print axioms lift_fixed
end LQG.Kinematics.Graph.PL.Lift
