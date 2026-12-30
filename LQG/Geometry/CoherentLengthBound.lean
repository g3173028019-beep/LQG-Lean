import LQG.Geometry.CoherentAngleClosure
import LQG.Geometry.BianchiLength

namespace LQG.Geometry.CoherentLengthBound
noncomputable section
open Matrix Finset Complex
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir (cas dot)
open LQG.Geometry.PhysicalGraspCasimir (geom_leg_casimir)
open LQG.Geometry.AngleMatrix (c c_pos c_cast cosine cosine_herm cosine_spectrum)
open LQG.Geometry.CoherentAngleClosure
open LQG.Geometry.WedgeFlux
open LQG.Geometry.BianchiLength

def W (m:ℕ) (j:Fin 4) := normSquared (spin m) 0 j

theorem D_herm (m:ℕ) (j:Fin 4) (hj:0≠j) : (D m 0 j)ᴴ=D m 0 j := by
  have h (a:LQG.Geometry.PauliGrasp.Axis) :
      (geomLegs (spin m) 0 a*geomLegs (spin m) j a)ᴴ=geomLegs (spin m) 0 a*geomLegs (spin m) j a := by
    rw [conjTranspose_mul,legs_herm,legs_herm,legs_commute _ j 0 hj.symm]
  simp only [D,dot,conjTranspose_add,h]

theorem wedge_formula (m:ℕ) (j:Fin 4) (hj:0≠j) :
    W m j=((c m)^2:ℝ) • (1:Mat (B m))-D m 0 j*D m 0 j-D m 0 j := by
  have h : ((c m:ℂ) • (1:Mat (B m)))*((c m:ℂ) •(1:Mat (B m)))=((c m)^2:ℝ) •(1:Mat (B m)) := by
    change ((c m:ℝ) • (1:Mat (B m)))*((c m:ℝ) •(1:Mat (B m)))=_
    rw [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,pow_two]
  unfold W
  rw [actual_norm_identity (spin m) 0 j hj]
  simp only [geom_leg_casimir,←c_cast,spin_eq,h,D]

theorem cosine_square_le (m:ℕ) (hm : 0 < m) (j:Fin 4) (hj:0≠j) : cosine (spin m) 0 j*cosine (spin m) 0 j≤1 := by
  have hp (i:Fin 4) : 0 < spin m i := by simpa only [spin_eq] using hm
  have hs:= (cosine_herm (spin m) 0 j hj).isSelfAdjoint
  have h := (cfc_le_algebraMap_iff (fun x:ℝ=>x^2) 1 (cosine (spin m) 0 j) (by fun_prop) hs).mpr (fun x hx=>by
    obtain ⟨hl,hu⟩:=cosine_spectrum (spin m) 0 j hj (hp 0) (hp j) x hx
    nlinarith [mul_nonneg (show 0≤1-x by linarith) (show 0≤1+x by linarith)])
  rw [cfc_pow_id _ 2 hs,map_one,pow_two] at h
  exact h

theorem D_squared_bound (m:ℕ) (hm : 0 < m) (j:Fin 4) (hj:0≠j) : D m 0 j*D m 0 j≤((c m)^2:ℝ) •(1:Mat (B m)) := by
  have hd : D m 0 j=(c m:ℝ) •cosine (spin m) 0 j := by
    rw [cosine_scaled m hm 0 j,smul_smul,mul_inv_cancel₀ (c_pos m hm).ne',one_smul]
  rw [hd,smul_mul_assoc,mul_smul_comm,smul_smul,←pow_two]
  exact smul_le_smul_of_nonneg_left (cosine_square_le m hm j hj) (sq_nonneg (c m))

theorem wedge_bounds (m:ℕ) (hm : 0 < m) (j:Fin 4) (hj:0≠j) :
    0 ≤ W m j+D m 0 j ∧ W m j≤((c m)^2:ℝ) •(1:Mat (B m))-D m 0 j := by
  have hp := star_mul_self_nonneg (D m 0 j)
  change 0 ≤ (D m 0 j)ᴴ*D m 0 j at hp
  rw [D_herm m j hj] at hp
  constructor
  · rw [wedge_formula m j hj,sub_add_cancel]
    exact sub_nonneg.mpr (D_squared_bound m hm j hj)
  · rw [wedge_formula m j hj]
    exact sub_le_sub_right (sub_le_self _ hp) _

def mass {k:Type} [Fintype k] (v:k→ℂ) : ℝ := (star v ⬝ᵥv).re
def form {k:Type} [Fintype k] (v:k→ℂ) (A:Mat k) : ℝ := (star v ⬝ᵥ(A*ᵥv)).re

theorem form_nonneg {k:Type} [Fintype k] [DecidableEq k] (v:k→ℂ) (A:Mat k) (h:0 ≤ A) : 0 ≤ form v A :=
  (Complex.le_def.mp (h.posSemidef.dotProduct_mulVec_nonneg v)).1

theorem form_add {k:Type} [Fintype k] (v:k→ℂ) (A B:Mat k) : form v (A+B)=form v A+form v B := by
  simp only [form,add_mulVec,dotProduct_add,Complex.add_re]
theorem form_sub {k:Type} [Fintype k] (v:k→ℂ) (A B:Mat k) : form v (A-B)=form v A-form v B := by
  simp only [form,sub_mulVec,dotProduct_sub,Complex.sub_re]
theorem form_smul {k:Type} [Fintype k] (v:k→ℂ) (A:Mat k) (r:ℝ) : form v (r •A)=r*form v A := by
  simp only [form,smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul]
theorem form_one {k:Type} [Fintype k] [DecidableEq k] (v:k→ℂ) : form v 1=mass v := by simp only [form,mass,one_mulVec]

theorem form_mono {k:Type} [Fintype k] [DecidableEq k] (v:k→ℂ) (A B:Mat k) (h:A≤B) : form v A≤form v B := by
  have hh:=form_nonneg v (B-A) (sub_nonneg.mpr h)
  rwa [form_sub,sub_nonneg] at hh

theorem D_sum_read (m:ℕ) (v:B m→ℂ) (hv:gauss (geomLegs (spin m)) v) :
    form v (D m 0 1)+form v (D m 0 2)+form v (D m 0 3)= -(c m)*mass v := by
  rw [←form_add,←form_add,form,dot_sum_gauss m v hv,dotProduct_neg,dotProduct_smul,Complex.neg_re]
  change -((c m:ℝ) • (star v ⬝ᵥv)).re=_
  rw [Complex.smul_re,smul_eq_mul,mass];ring

def wedgeSum (m:ℕ) (v:B m→ℂ) := form v (W m 1)+form v (W m 2)+form v (W m 3)

theorem wedge_sum_bounds (m:ℕ) (hm : 0 < m) (v:B m→ℂ) (hv:gauss (geomLegs (spin m)) v) :
    c m*mass v ≤ wedgeSum m v ∧ wedgeSum m v≤(3*(c m)^2+c m)*mass v := by
  have h (j:Fin 4) (hj:0≠j) : 0 ≤ form v (W m j)+form v (D m 0 j) ∧
      form v (W m j)≤(c m)^2*mass v-form v (D m 0 j) := by
    obtain ⟨hl,hu⟩:=wedge_bounds m hm j hj
    have hl' := form_nonneg v _ hl
    have hu' := form_mono v _ _ hu
    rw [form_add] at hl'
    rw [form_sub,form_smul,form_one] at hu'
    exact ⟨hl',hu'⟩
  have h1:=h 1 (by decide);have h2:=h 2 (by decide);have h3:=h 3 (by decide)
  have hsum:=D_sum_read m v hv
  unfold wedgeSum
  constructor <;>nlinarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

theorem length_square (κ:ℝ) (m:ℕ) (j:Fin 4) (hj:0≠j) :
    length κ (spin m) 0 j*length κ (spin m) 0 j=(1/4:ℝ) •lengthRad κ (spin m) 0 j := by
  unfold length
  rw [←cfc_mul (fun x:ℝ=>Real.sqrt x/2) (fun x:ℝ=>Real.sqrt x/2) _ (by fun_prop) (by fun_prop)]
  calc
    _ = cfc (fun x:ℝ=>(1/4)*x) (lengthRad κ (spin m) 0 j) := by
      apply cfc_congr
      intro x hx
      have hp:=spectrum_nonneg_of_nonneg (rad_nonneg κ (spin m) 0 j hj) hx
      calc _ = (1/4:ℝ)*(Real.sqrt x)^2 := by ring
           _ = _ := by rw [Real.sq_sqrt hp]
    _ = _ := by
      have hh : (lengthRad κ (spin m) 0 j).IsHermitian := by simpa only [sub_zero] using (rad_nonneg κ (spin m) 0 j hj).isHermitian
      exact cfc_const_mul_id _ _ hh.isSelfAdjoint

theorem inverse_gauss (κ:ℝ) (m:ℕ) (v:B m→ℂ) (hv:gauss (geomLegs (spin m)) v) :
    gauss (geomLegs (spin m)) (inverse κ (spin m)*ᵥv) := by
  intro a
  rw [mulVec_mulVec,←(inverse_commutes κ (spin m) a).eq,←mulVec_mulVec,hv a,mulVec_zero]

theorem sandwich_form {k:Type} [Fintype k] (w:k→ℂ) (H Y:Mat k) (hH:Hᴴ=H) :
    form w (H*Y*H)=form (H*ᵥw) Y := by
  simp only [form,←mulVec_mulVec,star_mulVec,hH,←dotProduct_mulVec]

theorem length_read (κ:ℝ) (m:ℕ) (j:Fin 4) (hj:0≠j) (v:B m→ℂ) :
    form v (length κ (spin m) 0 j*length κ (spin m) 0 j)=
      (κ^4/4)*form (inverse κ (spin m)*ᵥv) (W m j) := by
  have hI : (inverse κ (spin m))ᴴ=inverse κ (spin m) := by simpa using (inverse_nonneg κ (spin m)).isHermitian.eq
  rw [length_square κ m j hj,form_smul,lengthRad,sandwich_form _ _ _ hI,fluxNormSq,form_smul]
  unfold W;ring

def state (m:ℕ) : B m→ℂ := LQG.Geometry.CoherentAreaScale.normalized m
def inverseState (κ:ℝ) (m:ℕ) := inverse κ (spin m)*ᵥstate m
def lengthSqSum (κ:ℝ) (m:ℕ) :=
  form (state m) (length κ (spin m) 0 1*length κ (spin m) 0 1)+
  form (state m) (length κ (spin m) 0 2*length κ (spin m) 0 2)+
  form (state m) (length κ (spin m) 0 3*length κ (spin m) 0 3)

theorem actual_length_bounds (κ:ℝ) (m:ℕ) (hm : 0 < m) :
    (κ^4/4)*c m*mass (inverseState κ m)≤lengthSqSum κ m ∧
    lengthSqSum κ m≤(κ^4/4)*(3*(c m)^2+c m)*mass (inverseState κ m) := by
  have hg : gauss (geomLegs (spin m)) (inverseState κ m) := inverse_gauss κ m _ (LQG.Geometry.CoherentAreaScale.normalized_gauss m)
  have h:=wedge_sum_bounds m hm _ hg
  have h0 : 0≤κ^4/4 := by positivity
  have hl:=mul_le_mul_of_nonneg_left h.1 h0
  have hu:=mul_le_mul_of_nonneg_left h.2 h0
  have he : lengthSqSum κ m=(κ^4/4)*wedgeSum m (inverseState κ m) := by
    unfold lengthSqSum wedgeSum inverseState
    rw [length_read κ m 1 (by decide),length_read κ m 2 (by decide),length_read κ m 3 (by decide)]
    ring
  rw [he]
  constructor <;> nlinarith

#print axioms wedge_sum_bounds
#print axioms length_square
#print axioms length_read
#print axioms actual_length_bounds
end
end LQG.Geometry.CoherentLengthBound
