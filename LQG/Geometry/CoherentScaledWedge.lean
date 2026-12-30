import LQG.Geometry.CoherentCosineShapeLimit
import LQG.Geometry.WedgeFlux

namespace LQG.Geometry.CoherentScaledWedge
noncomputable section
open Matrix Complex
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ALGauss
open LQG.Geometry.AngleMatrix (c c_pos c_cast cosine cosine_herm)
open LQG.Geometry.CoherentAngleClosure (spin spin_eq D cosine_scaled)
open LQG.Geometry.PhysicalGraspCasimir (geom_leg_casimir)
open LQG.Geometry.WedgeFlux (normSquared actual_norm_identity actual_norm_nonneg)

def scaledWedge (n:ℕ) (i j:Fin 4) : Mat (SpinBasis (spin n)) := ((c n)^2)⁻¹ •normSquared (spin n) i j

def wedgePoly (n:ℕ) (x:ℝ) := 1-x*x-(c n)⁻¹*x

theorem dot_from_cosine (n:ℕ) (hn:0<n) (i j:Fin 4) : D n i j=(c n) •cosine (spin n) i j := by
  rw [cosine_scaled n hn i j,smul_smul,mul_inv_cancel₀ (c_pos n hn).ne',one_smul]

theorem wedge_polynomial (n:ℕ) (hn:0<n) (i j:Fin 4) (hij:i≠j) : scaledWedge n i j=1-cosine (spin n) i j*cosine (spin n) i j-(c n)⁻¹ •cosine (spin n) i j := by
  let A:=cosine (spin n) i j
  let r:=c n
  have hr: r≠0 := (c_pos n hn).ne'
  have hC (k:Fin 4) : LQG.Geometry.GeneralGraspCasimir.cas (geomLegs (spin n) k)=(r:ℝ) •(1:Mat (SpinBasis (spin n))) := by
    rw [geom_leg_casimir,←c_cast,spin_eq]
    rfl
  unfold scaledWedge
  rw [actual_norm_identity _ _ _ hij,hC,hC]
  change (r^2)⁻¹ •((r •(1:Mat (SpinBasis (spin n))))*(r •1)-D n i j*D n i j-D n i j)=1-A*A-r⁻¹ •A
  rw [dot_from_cosine n hn i j]
  change (r^2)⁻¹ •((r •(1:Mat (SpinBasis (spin n))))*(r •1)-(r •A)*(r •A)-r •A)=1-A*A-r⁻¹ •A
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,smul_sub]
  have h1:(r^2)⁻¹*(r*r)=1 := by field_simp [hr] <;> ring
  have h2:(r^2)⁻¹*r=r⁻¹ := by field_simp [hr] <;> ring
  rw [h1,h2,one_smul,one_smul]

theorem wedge_cfc (n:ℕ) (hn:0<n) (i j:Fin 4) (hij:i≠j) : scaledWedge n i j=cfc (wedgePoly n) (cosine (spin n) i j) := by
  let A:=cosine (spin n) i j
  have hA:A.IsHermitian:=cosine_herm _ _ _ hij
  rw [wedge_polynomial n hn i j hij]
  change 1-A*A-(c n)⁻¹ •A=cfc (fun x:ℝ=>1-x*x-(c n)⁻¹*x) A
  rw [cfc_sub (fun x:ℝ=>1-x*x) (fun x:ℝ=>(c n)⁻¹*x) A (by fun_prop) (by fun_prop),cfc_sub (fun _:ℝ=>1) (fun x:ℝ=>x*x) A (by fun_prop) (by fun_prop),cfc_mul (fun x:ℝ=>x) (fun x:ℝ=>x) A continuous_id.continuousOn continuous_id.continuousOn,cfc_const_mul (c n)⁻¹ (fun x:ℝ=>x) A continuous_id.continuousOn,cfc_id' ℝ A hA.isSelfAdjoint,cfc_const 1 A hA.isSelfAdjoint,Algebra.algebraMap_eq_smul_one,one_smul]

theorem scaled_nonneg (n:ℕ) (i j:Fin 4) (hij:i≠j) : 0 ≤ scaledWedge n i j := by unfold scaledWedge;exact ((actual_norm_nonneg _ _ _ hij).posSemidef.smul (by positivity)).nonneg

#print axioms wedge_cfc
#print axioms scaled_nonneg
end
end LQG.Geometry.CoherentScaledWedge
