import LQG.Geometry.VertexJointGaussRank
import LQG.Geometry.HighValenceSchurChannels

namespace LQG.Geometry.HighValenceRealHaar
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.VertexGaugeFlow (net)
open LQG.Geometry.HighValenceSchurChannels (net_inv)
open LQG.Geometry.HighValenceHaarRank (allProjector fixedSpace)
open LQG.Geometry.VertexJointGaussRank (P_entry P_range P_fixes)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem P_herm (n:ι→ℕ) : (allProjector n)ᴴ=allProjector n := by
  ext p q
  rw [Matrix.conjTranspose_apply,P_entry,P_entry,Complex.star_def,←integral_conj]
  have h (g:SU2) : (starRingEnd ℂ) (net n g q p)=net n g⁻¹ p q := (congrArg (fun M:Mat (SpinBasis n)=>M p q) (net_inv n g)).symm
  calc
    _=∫g:SU2,net n g⁻¹ p q ∂H := integral_congr_ae (Filter.Eventually.of_forall h)
    _=_ := integral_inv_eq_self (fun g:SU2=>net n g p q) H

theorem P_idem (n:ι→ℕ) : allProjector n*allProjector n=allProjector n := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←mulVec_mulVec]
  exact P_fixes n _ (P_range n v)

variable {m:Type} [Fintype m] [DecidableEq m]

theorem cj_mulVec (A:Mat m) (v:m→ℂ) : cjM A*ᵥcjV v=cjV (A*ᵥv) := by
  funext i
  change ((A.map (starRingEnd ℂ))*ᵥ(cjV v)) i=starRingEnd ℂ ((A*ᵥv) i)
  simp [Matrix.mulVec,dotProduct,cjV,Matrix.map_apply,map_sum,map_mul]

theorem cjV_involutive (v:m→ℂ) : cjV (cjV v)=v := by funext i;simp [cjV]

theorem cj_P_apply (n:ι→ℕ) (v:SpinBasis n→ℂ) : cjM (allProjector n)*ᵥv=cjV (allProjector n*ᵥcjV v) := by
  have h:=cj_mulVec (allProjector n) (cjV v)
  rw [cjV_involutive] at h
  exact h

theorem gauss_conj (n:ι→ℕ) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) : gauss (geomLegs n) (cjV v) := partner_gauss _ (geom_x n) (geom_y n) (geom_z n) v hv

theorem cj_P_range (n:ι→ℕ) (v:SpinBasis n→ℂ) : gauss (geomLegs n) (cjM (allProjector n)*ᵥv) := by
  rw [cj_P_apply]
  exact gauss_conj n _ (P_range n (cjV v))

theorem cj_P_fixes (n:ι→ℕ) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) : cjM (allProjector n)*ᵥv=v := by rw [cj_P_apply,P_fixes n _ (gauss_conj n v hv),cjV_involutive]

theorem cj_P_herm (n:ι→ℕ) : (cjM (allProjector n))ᴴ=cjM (allProjector n) := by
  ext p q
  have h:=congrArg (fun M:Mat (SpinBasis n)=>M p q) (P_herm n)
  exact congrArg (starRingEnd ℂ) h

theorem P_real (n:ι→ℕ) : cjM (allProjector n)=allProjector n := by
  have h1:allProjector n*cjM (allProjector n)=cjM (allProjector n) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v;rw [←mulVec_mulVec];exact P_fixes n _ (cj_P_range n v)
  have h2:cjM (allProjector n)*allProjector n=allProjector n := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v;rw [←mulVec_mulVec];exact cj_P_fixes n _ (P_range n v)
  have ht:=congrArg Matrix.conjTranspose h1
  simp only [conjTranspose_mul,P_herm,cj_P_herm] at ht
  exact ht.symm.trans h2

theorem P_commutes (n:ι→ℕ) (A:Mat (SpinBasis n)) (hA:Aᴴ=A) (hclose:∀v,gauss (geomLegs n) v → gauss (geomLegs n) (A*ᵥv)) : A*allProjector n=allProjector n*A := by
  have h:allProjector n*A*allProjector n=A*allProjector n := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [←mulVec_mulVec]
    exact P_fixes n _ (hclose _ (P_range n v))
  have ht:=congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul,P_herm,hA,←Matrix.mul_assoc] at ht
  exact h.symm.trans ht

#print axioms P_herm
#print axioms P_real
#print axioms P_commutes
end
end LQG.Geometry.HighValenceRealHaar
