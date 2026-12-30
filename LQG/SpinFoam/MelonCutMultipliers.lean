import LQG.SpinFoam.MelonAffineChart
import LQG.SpinFoam.MelonFullGaussSupport
import LQG.SpinFoam.MelonCutPolynomialMoment

/-! Transport the checked affine chart to the six actual Internal
face indices. The multipliers after reindexing are *cut products* of
three or four original closed face return factors. All affine
coefficients are the verified 0/1 incidence coefficients. -/
namespace LQG.SpinFoam.Melon
open Complex Finset
noncomputable section

def indexFace (i : Fin 6) : Internal := ![f01,f02,f03,f12,f13,f23] i
lemma index_face_bijective : Function.Bijective indexFace := by decide
def indexEquiv : Fin 6≃Internal := Equiv.ofBijective indexFace index_face_bijective
def faceIndex (e : Internal) : Fin 6 := indexEquiv.symm e

def spinsOf (n : BulkParity.Labels) : Melon.Spins := fun e=>BulkParity.coordinate n (faceIndex e)

lemma coordinate_table (n : Melon.Spins) (i : Fin 6) :
    BulkParity.coordinate (integerLabels n) i=n (indexFace i) := by
  fin_cases i <;> rfl

lemma spins_inverse (n : Melon.Spins) : spinsOf (integerLabels n)=n := by
  funext e
  rw [spinsOf,coordinate_table]
  exact congrArg n (indexEquiv.apply_symm_apply e)

lemma label_inverse (l : BulkParity.Labels) : integerLabels (spinsOf l)=l := by
  have H (i : Fin 6) : faceIndex (indexFace i)=i := indexEquiv.symm_apply_apply i
  cases l
  unfold integerLabels spinsOf
  congr 1
  all_goals first
    | change BulkParity.coordinate _ (faceIndex (indexFace 0)) = _;rw [H];rfl
    | change BulkParity.coordinate _ (faceIndex (indexFace 1)) = _;rw [H];rfl
    | change BulkParity.coordinate _ (faceIndex (indexFace 2)) = _;rw [H];rfl
    | change BulkParity.coordinate _ (faceIndex (indexFace 3)) = _;rw [H];rfl
    | change BulkParity.coordinate _ (faceIndex (indexFace 4)) = _;rw [H];rfl
    | change BulkParity.coordinate _ (faceIndex (indexFace 5)) = _;rw [H];rfl

def apexA (e : Internal) (j : Fin 4) := BulkParity.apexIncidence (faceIndex e) j
def sectorC (s : Fin 3) (e : Internal) := BulkParity.sectorOffset s (faceIndex e)
def sectorA (s : Fin 3) (e : Internal) (j : Fin 6) := BulkParity.sectorIncidence s (faceIndex e) j

lemma apex_spin_affine (x : Fin 4→ℕ) :
    spinsOf (BulkParity.apexLabels x)=affineLabel (fun _=>0) apexA x := by
  funext e
  rw [spinsOf,BulkParity.apex_affine]
  simp only [affineLabel,zero_add,Fin.sum_univ_four,BulkParity.dot4,apexA]

lemma sector_spin_affine (s : Fin 3) (x : Fin 6→ℕ) :
    spinsOf (BulkParity.sectorLabels s x)=affineLabel (sectorC s) (sectorA s) x := by
  funext e
  rw [spinsOf,BulkParity.sector_affine]
  simp [affineLabel,Fin.sum_univ_succ,BulkParity.dot6,sectorC,sectorA,Nat.add_assoc]

lemma apex_column (j : Fin 4) : ∑e:Internal,apexA e j=3 := by
  rw [←Fintype.sum_equiv indexEquiv]
  · simp [apexA,faceIndex,indexEquiv.symm_apply_apply,Fin.sum_univ_succ,BulkParity.sumSix,
      Nat.add_assoc,BulkParity.apex_column_count]
  · intro i; rfl

lemma sector_column (s : Fin 3) (j : Fin 6) :
    ∑e:Internal,sectorA s e j=if j.val<4 then 3 else 4 := by
  rw [←Fintype.sum_equiv indexEquiv]
  · simp [sectorA,faceIndex,indexEquiv.symm_apply_apply,Fin.sum_univ_succ,BulkParity.sumSix,
      Nat.add_assoc,BulkParity.sector_column_count]
  · intro i;rfl

def faceMonomial (z : Internal→ℂ) (n : Melon.Spins) : ℂ := ∏e,z e ^ n e

def multiplier {J : Type*} [Fintype J] (z : Internal→ℂ) (A : Internal→J→ℕ) (j : J) : ℂ :=
  ∏e,z e^(A e j)

lemma transformed_monomial {J : Type*} [Fintype J] (c : Internal→ℕ) (A : Internal→J→ℕ)
    (z : Internal→ℂ) (x : J→ℕ) :
    faceMonomial z (affineLabel c A x)=faceMonomial z c * ∏j,multiplier z A j ^ x j := by
  simp only [faceMonomial,affineLabel,pow_add,prod_mul_distrib,←prod_pow_eq_pow_sum,pow_mul]
  rw [prod_comm]
  simp only [multiplier,prod_pow]

lemma multiplier_bound {J : Type*} [Fintype J] (z : Internal→ℂ) (A : Internal→J→ℕ) (j : J)
    (q : ℝ) (q0 : 0≤q) (hz : ∀e,‖z e‖≤q) :
    ‖multiplier z A j‖≤q^(∑e:Internal,A e j) := by
  rw [multiplier,norm_prod,←prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _=>norm_nonneg _)
  intro e _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz e) _

lemma apex_multiplier_strict (z : Internal→ℂ) (hz : ∀e,‖z e‖<1) (j : Fin 4) :
    ‖multiplier z apexA j‖<1 := by
  let q := univ.sup' univ_nonempty (fun e:Internal=>‖z e‖)
  have q0 : 0≤q := (norm_nonneg (z f01)).trans (le_sup' (fun e=>‖z e‖) (mem_univ f01))
  have q1 : q<1 := (sup'_lt_iff _).mpr (fun e _=>hz e)
  have H := multiplier_bound z apexA j q q0 (fun e=>le_sup' (fun e=>‖z e‖) (mem_univ e))
  rw [apex_column] at H
  exact H.trans_lt (pow_lt_one₀ q0 q1 (by decide))

lemma sector_multiplier_strict (z : Internal→ℂ) (hz : ∀e,‖z e‖<1) (s : Fin 3) (j : Fin 6) :
    ‖multiplier z (sectorA s) j‖<1 := by
  let q := univ.sup' univ_nonempty (fun e:Internal=>‖z e‖)
  have q0 : 0≤q := (norm_nonneg (z f01)).trans (le_sup' (fun e=>‖z e‖) (mem_univ f01))
  have q1 : q<1 := (sup'_lt_iff _).mpr (fun e _=>hz e)
  have H := multiplier_bound z (sectorA s) j q q0 (fun e=>le_sup' (fun e=>‖z e‖) (mem_univ e))
  rw [sector_column] at H
  split_ifs at H
  · exact H.trans_lt (pow_lt_one₀ q0 q1 (by decide))
  · exact H.trans_lt (pow_lt_one₀ q0 q1 (by decide))

def physicalSpinMonomial (z : Internal→ℂ) (n : Melon.Spins) : ℂ :=
  (∏e:Internal,((n e:ℂ)+1)^3)*faceMonomial z n

lemma apex_rational (z : Internal→ℂ) (h : ∀e,‖z e‖<1) :
    HasSum (fun x : Fin 4→ℕ => physicalSpinMonomial z (spinsOf (BulkParity.apexLabels x)))
      (sectorRational (fun _=>0) apexA (multiplier z apexA)) := by
  have R := sector_moment (fun _=>0) apexA (multiplier z apexA) (apex_multiplier_strict z h)
  apply R.congr
  intro x
  rw [physicalSpinMonomial,apex_spin_affine,transformed_monomial]
  simp [faceMonomial]

lemma positive_sector_rational (z : Internal→ℂ) (h : ∀e,‖z e‖<1) (s : Fin 3) :
    HasSum (fun x : Fin 6→ℕ => physicalSpinMonomial z (spinsOf (BulkParity.sectorLabels s x)))
      (faceMonomial z (sectorC s)*sectorRational (sectorC s) (sectorA s) (multiplier z (sectorA s))) := by
  have R := (sector_moment (sectorC s) (sectorA s) (multiplier z (sectorA s))
    (sector_multiplier_strict z h s)).mul_left (faceMonomial z (sectorC s))
  apply R.congr
  intro x
  rw [physicalSpinMonomial,sector_spin_affine,transformed_monomial]
  ring

#print axioms transformed_monomial
#print axioms apex_rational
#print axioms positive_sector_rational
end
end LQG.SpinFoam.Melon
