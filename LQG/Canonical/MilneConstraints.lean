import LQG.Canonical.MilneConnection
/-! Exact on-shell/off-shell distinction for a full field on the
hyperboloid, not a homogeneous zero-mode bracket. Both Gauss and the
actual smeared-vector density vanish for arbitrary shift on the chart.
Density one; multiplying by any positive density (e.g. the factor for
weight 4/3 on this nondegenerate patch) preserves the distinction. -/
namespace LQG.Canonical.Milne
noncomputable section
open Matrix LQG.Canonical.Plaquette
theorem det_e (ℓ:ℝ) (x:V3):fiberDet (fun a=>e ℓ a x)=(ℓ*(x 0)⁻¹)^3:=by
  simp [fiberDet,e,K,wave,basis,cross_apply,dotProduct,Fin.sum_univ_three];ring
theorem termK (ℓ:ℝ) (x:V3):
    cyclicPair (fun a=>e ℓ a x) (fun a b=>K a x ⨯₃ K b x)=3*ℓ*(x 0)⁻¹^3:=by
  simp [cyclicPair,e,K,wave,basis,cross_apply,dotProduct,Fin.sum_univ_three];ring
theorem gauss_zero (ℓ γ:ℝ) (x:V3) (hx:x 0≠0): gauss (connection Γ K γ) (triadFlux (e ℓ)) x=0:=by
  have er:ChartRegular (e ℓ) x:=fun a b i=>((jet x hx a (basis b) i).const_mul ℓ).differentiableAt
  rw [gauss_connection_shift,gauss_compatible Γ (e ℓ) x er (torsion_e ℓ x hx)]
  have z:extrinsicGauss (fun a=>K a x) (fun a=>triadFlux (e ℓ) a x)=0:=by
    funext i;fin_cases i <;> simp [e,K,wave,basis,cross_apply,triadFlux,fiberFlux,extrinsicGauss,Fin.sum_univ_three]
  simp [z]
theorem vector_zero (ℓ γ:ℝ) (N:Shift) (x:V3) (hx:x 0≠0):
    vectorConstraint N (connection Γ K γ) (triadFlux (e ℓ)) x=0:=by
  simp only [vectorConstraint,transportCurvature,physical_F γ x hx,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  have orth (a b:Coord):triadFlux (e ℓ) a x ⬝ᵥ (K b x ⨯₃ K a x)=0:=by
    fin_cases a <;> fin_cases b <;> simp [e,K,wave,basis,cross_apply,triadFlux,fiberFlux,dotProduct,Fin.sum_univ_three]
  simp [orth]
theorem distinct (ℓ κ γ:ℝ) (hl:0<ℓ) (hk:0<κ) (x:V3) (hx:0<x 0):
    holstDensity Γ (e ℓ) K κ γ x=0 ∧
    euclidDensity κ (e ℓ) (connection Γ K γ) x=3*ℓ*(1+γ^2)/(κ*(x 0)^3) ∧
    0<euclidDensity κ (e ℓ) (connection Γ K γ) x:=by
  have hz:∀a b,lorCurvature Γ K x γ a b=0:=by intro a b;rw [lorCurvature,physical_F γ x hx.ne',sub_self]
  have h:holstDensity Γ (e ℓ) K κ γ x=0:=by simp [holstDensity,scalarNumerator,hz]
  have hp:0<fiberDet (fun a=>e ℓ a x):=by rw [det_e];positivity
  have d:=holstDensity_split Γ (e ℓ) K κ γ x hp hk.ne'
  rw [h,termK] at d
  have eq:=sub_eq_zero.mp d.symm
  refine ⟨h,?_,?_⟩ <;> rw [eq]
  · field_simp <;> ring
  · positivity
theorem all_constraints (ℓ κ γ:ℝ) (hl:0<ℓ) (hk:0<κ) (N:Shift) (x:V3) (hx:0<x 0):
    gauss (connection Γ K γ) (triadFlux (e ℓ)) x=0 ∧
    improvedConstraint N (connection Γ K γ) (triadFlux (e ℓ)) x=0 ∧
    holstDensity Γ (e ℓ) K κ γ x=0 ∧ 0<euclidDensity κ (e ℓ) (connection Γ K γ) x:=by
  refine ⟨gauss_zero ℓ γ x hx.ne',?_,(distinct ℓ κ γ hl hk x hx).1,(distinct ℓ κ γ hl hk x hx).2.2⟩
  simp [improvedConstraint,vector_zero ℓ γ N x hx.ne',gauss_zero ℓ γ x hx.ne']
#print axioms all_constraints
#print axioms distinct
end
end LQG.Canonical.Milne
