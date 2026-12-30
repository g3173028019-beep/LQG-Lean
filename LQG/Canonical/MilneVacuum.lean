import LQG.Canonical.MilneConstraints
import LQG.Canonical.MilneSpacetime
/-! Identify the metric and second fundamental form used by the real
constraints with those of the embedded Minkowski slice, including all
mixed tangent directions. No on-shell assumption or minisuperspace
Hamiltonian. Factor ℓ/q⁰ is positive for future proper time. -/
namespace LQG.Canonical.Milne
noncomputable section
open Matrix LQG.Canonical.Cartan4 LQG.Canonical.Plaquette
def contract (A:Form1) (p h:V3):V3:=∑i,h i • A i p
theorem coframe (ℓ:ℝ) (p h:V3):contract (e ℓ) p h=(ℓ*(p 0)⁻¹) •h:=by
  funext i;fin_cases i <;> simp [contract,Fin.sum_univ_three,e,K,wave,basis] <;> ring
theorem shape (p h:V3):contract K p h=(p 0)⁻¹ •h:=by
  funext i;fin_cases i <;> simp [contract,Fin.sum_univ_three,K,wave,basis] <;> ring
theorem embedding_forms (ℓ:ℝ) (p h k:V3) (hu:p 0≠0):
    eta (ℓ •dn p h) (ℓ •dn p k)=contract (e ℓ) p h ⬝ᵥ contract (e ℓ) p k ∧
    eta (dn p h) (ℓ •dn p k)=contract K p h ⬝ᵥ contract (e ℓ) p k:=by
  simp only [coframe,shape,Samuel.eta_smul_l,Samuel.eta_smul_r,dn_pair p h k hu,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,div_eq_mul_inv,inv_pow];constructor <;> ring
theorem spin_unique (ℓ:ℝ) (hl:0<ℓ) (p:V3) (hu:0<p 0):
    (fun a=>Γ a p)=(fun a=>canonicalGamma (e ℓ) a p):=by
  have d:0<fiberDet (fun a=>e ℓ a p):=by rw [det_e];positivity
  exact canonicalGamma_unique Γ (e ℓ) p d.ne' (torsion_e ℓ p hu.ne')
theorem cover_future {v:V} (hT:0<v 0) (hc:eta v v<0):
    ∃τ:ℝ,∃p:V3,0<τ ∧ 0<p 0 ∧ X τ p=v:=by
  let τ:=Real.sqrt (-eta v v)
  have ht:0<τ:=Real.sqrt_pos.mpr (by linarith)
  have hr:τ^2= -eta v v:=Real.sq_sqrt (by linarith)
  have hu:0<v 0+v 1:=by
    by_contra! bad
    have le:v 0≤ -v 1:=by linarith
    have b:=mul_self_le_mul_self hT.le le
    unfold eta at hc;nlinarith [sq_nonneg (v 2),sq_nonneg (v 3)]
  exact ⟨τ,_,ht,div_pos ht hu,reconstruct v hr ht.ne' hu.ne'⟩
theorem same_flat_spacetime {v:V} (hT:0<v 0) (hc:eta v v<0)
    (κ γ:ℝ) (hk:0<κ) (N:Shift):
    ∃τ:ℝ,∃p:V3,0<τ ∧ 0<p 0 ∧ X τ p=v ∧
      gauss (connection Γ K γ) (triadFlux (e τ)) p=0 ∧
      improvedConstraint N (connection Γ K γ) (triadFlux (e τ)) p=0 ∧
      holstDensity Γ (e τ) K κ γ p=0 ∧
      euclidDensity κ (e τ) (connection Γ K γ) p=3*τ*(1+γ^2)/(κ*(p 0)^3) ∧
      0<euclidDensity κ (e τ) (connection Γ K γ) p:=by
  obtain ⟨τ,p,hτ,hu,R⟩:=cover_future hT hc
  obtain ⟨g,d,l,pos⟩:=all_constraints τ κ γ hτ hk N p hu
  exact ⟨τ,p,hτ,hu,R,g,d,l,(distinct τ κ γ hτ hk p hu).2.1,pos⟩
#print axioms embedding_forms
#print axioms spin_unique
#print axioms same_flat_spacetime
end
end LQG.Canonical.Milne
