import LQG.SpinFoam.PortFiveStar
/-! Product of positive local *majorants* on the product site Haar measure,
distinct from factorization of a coupled multi-plaquette amplitude. -/
noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace LQG.Continuum.CubeStar
theorem repeated_sites {V X:Type*}[Fintype V][MeasurableSpace X]
 (μ:Measure X)[SigmaFinite μ](f:X→ℝ≥0∞)(m:Measurable f):
 (∫⁻x:V→X,∏v,f (x v) ∂(Measure.pi fun _:V=>μ))=
 (∫⁻y,f y ∂μ)^(Fintype.card V):=by
  classical
  let e:=Fintype.equivFin V
  let Q:=MeasurableEquiv.piCongrLeft (fun _:V=>X) e.symm
  have M:=measurePreserving_piCongrLeft (fun _:V=>μ) e.symm
  have r (z:Fin (Fintype.card V)→X)(v:V):Q z v=z (e v):=by
    change Equiv.piCongrLeft (fun _:V=>X) e.symm z v=_
    rw [Equiv.piCongrLeft_apply_eq_cast];simp
  have map:=M.lintegral_comp_emb Q.measurableEmbedding (fun x:V→X=>∏v,f (x v))
  change (∫⁻z,∏v,f (Q z v) ∂(Measure.pi (fun _:Fin (Fintype.card V)=>μ)))=_ at map
  rw [←map];simp_rw [r]
  have E(z:Fin (Fintype.card V)→X):(∏v:V,f (z (e v)))=∏i:Fin (Fintype.card V),f (z i):=
    Equiv.prod_comp e (fun i=>f (z i))
  simp_rw [E];rw [LQG.SpinFoam.LightlikePort.lintegral_pi_prod μ (fun _:Fin (Fintype.card V)=>f) (fun _=>m)]
  simp
#print axioms repeated_sites
end LQG.Continuum.CubeStar
