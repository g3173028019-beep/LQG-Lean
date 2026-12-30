import LQG.SpinFoam.MelonPoleFaceAllocation
import LQG.SpinFoam.MelonCutResonanceControl

/-! The exact incidence matching turns the Gauss-reduced rational
expression into a separable angular majorant. The four singleton
sectors use one unavoidable denominator per represented face; the
positive chart uses exactly one per each of all six faces. Each
remaining moment power is charged to its originating physical face
dimension factor, so each face receives at most three additional
denominators. This is a majorant for absolute values, not a
lower bound or an actual divergence exponent. -/
namespace LQG.SpinFoam.Melon
open Complex Finset
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

def choiceRadial (D : J→ℝ) (j : Option J) : ℝ := j.elim 1 D

lemma regroup_radial_choices (D : J→ℝ) (σ : Selection J) :
    (∏p:Factors,choiceRadial D (σ p))=∏j:J,D j^multiplicity σ j := by
  rw [←Finset.prod_fiberwise' (univ:Finset Factors) σ (choiceRadial D)]
  simp only [Fintype.prod_option,choiceRadial,Option.elim_none,Option.elim_some,prod_const,one_pow,one_mul,multiplicity]

lemma nonzero_coefficient_visit (c : Internal→ℕ) (A : Internal→J→ℕ)
    (σ : Selection J) (h : coefficient c A σ≠0)
    (p : Factors) (j : J) (H : σ p=some j) : A p.1 j≠0 := by
  intro zero
  apply h
  unfold coefficient
  apply Finset.prod_eq_zero (mem_univ p)
  simp [choiceCoefficient,H,zero]

lemma representative_product_bound (A : Internal→J→ℕ) (f : Internal→ℝ)
    (D : J→ℝ) (hf : ∀e,1≤f e) (hD : ∀j,1≤D j)
    (hA : ∀e j,A e j≠0→D j≤f e)
    (repr : J→Internal) (hinj : Function.Injective repr)
    (visited : ∀j,A (repr j) j≠0) :
    (∏j,D j)≤∏e,f e := by
  classical
  calc
    _ ≤ ∏j,f (repr j) :=
      prod_le_prod₀ (fun j _=>(zero_le_one.trans (hD j))) (fun j _=>hA _ _ (visited j))
    _ = ∏e∈univ.image repr,f e := by
      rw [Finset.prod_image (fun _ _ _ _ h=>hinj h)]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
      (fun e _=>zero_le_one.trans (hf e)) (fun e _ _=>hf e)

lemma source_product_bound (c : Internal→ℕ) (A : Internal→J→ℕ)
    (f : Internal→ℝ) (D : J→ℝ) (hf : ∀e,1≤f e) (hD : ∀j,1≤D j)
    (hA : ∀e j,A e j≠0→D j≤f e)
    (σ : Selection J) (h : coefficient c A σ≠0) :
    (∏j,D j^multiplicity σ j)≤∏e,f e^3 := by
  rw [←regroup_radial_choices]
  have C(p:Factors): choiceRadial D (σ p) ≤ f p.1 := by
    cases H:σ p with
    | none => simpa [choiceRadial,H] using hf p.1
    | some j =>
      simpa [choiceRadial,H] using hA p.1 j (nonzero_coefficient_visit c A σ h p j H)
  have NN (p : Factors) : 0≤choiceRadial D (σ p) := by
    cases H:σ p with
    | none => simp [choiceRadial,H]
    | some j => simpa [choiceRadial,H] using zero_le_one.trans (hD j)
  calc
    _ ≤ ∏p:Factors,f p.1 := prod_le_prod₀ (fun p _=>NN p) (fun p _=>C p)
    _ = _ := by simp [Fintype.prod_prod_type,prod_const,card_univ,Fintype.card_fin]

theorem allocated_moment_product (c : Internal→ℕ) (A : Internal→J→ℕ)
    (f : Internal→ℝ) (D : J→ℝ) (hf : ∀e,1≤f e) (hD : ∀j,1≤D j)
    (hA : ∀e j,A e j≠0→D j≤f e)
    (repr : J→Internal) (hinj : Function.Injective repr)
    (visited : ∀j,A (repr j) j≠0)
    (σ : Selection J) (h : coefficient c A σ≠0) :
    (∏j,D j^(multiplicity σ j+1))≤∏e,f e^4 := by
  simp only [pow_succ,prod_mul_distrib]
  have S := source_product_bound c A f D hf hD hA σ h
  have R := representative_product_bound A f D hf hD hA repr hinj visited
  calc
    _ ≤ (∏e,f e^3)*(∏e,f e) := mul_le_mul S R
      (prod_nonneg fun j _=>zero_le_one.trans (hD j))
      (prod_nonneg fun e _=>pow_nonneg (zero_le_one.trans (hf e)) _)
    _ = _ := by simp only [pow_succ,prod_mul_distrib]

def apexFaceRepresentative (j : Fin 4) : Internal := indexFace (BulkParity.apexRepresentative j)
def sectorFaceRepresentative (s : Fin 3) (j : Fin 6) : Internal :=
  indexFace (BulkParity.sectorRepresentative s j)

lemma apex_face_rep_inj : Function.Injective apexFaceRepresentative :=
  fun _ _ h=>BulkParity.apex_representative_injective (index_face_bijective.1 h)

lemma sector_face_rep_inj (s : Fin 3) : Function.Injective (sectorFaceRepresentative s) :=
  fun _ _ h=>BulkParity.sector_representative_injective s (index_face_bijective.1 h)

lemma apex_face_rep_visits (j : Fin 4) : apexA (apexFaceRepresentative j) j≠0 := by
  unfold apexA apexFaceRepresentative faceIndex
  rw [show indexFace (BulkParity.apexRepresentative j) =
    indexEquiv (BulkParity.apexRepresentative j) from rfl,indexEquiv.symm_apply_apply,
    BulkParity.apex_representative_visit]
  decide

lemma sector_face_rep_visits (s : Fin 3) (j : Fin 6) :
    sectorA s (sectorFaceRepresentative s j) j≠0 := by
  unfold sectorA sectorFaceRepresentative faceIndex
  rw [show indexFace (BulkParity.sectorRepresentative s j) =
    indexEquiv (BulkParity.sectorRepresentative s j) from rfl,indexEquiv.symm_apply_apply,
    BulkParity.sector_representative_visit]
  decide

def faceRadial (z : Internal→ℂ) (e : Internal) : ℝ := (1-‖z e‖)⁻¹

def cycleRadial (z : Internal→ℂ) (A : Internal→J→ℕ) (j : J) : ℝ :=
  (1-‖multiplier z A j‖)⁻¹

lemma multiplier_norm_visiting (z : Internal→ℂ) (h : ∀e,‖z e‖≤1)
    (A : Internal→J→ℕ) (e : Internal) (j : J) (hj : A e j≠0) :
    ‖multiplier z A j‖≤‖z e‖ := by
  classical
  simp only [multiplier,norm_prod,norm_pow]
  rw [←mul_prod_erase univ (fun i:Internal=>‖z i‖^A i j) (mem_univ e)]
  have P : (∏ i∈univ.erase e,‖z i‖^A i j)≤1 :=
    prod_le_one₀ (fun i _=>pow_nonneg (norm_nonneg _) _) (fun i _=>pow_le_one₀ (norm_nonneg _) (h i))
  have E : ‖z e‖^A e j≤‖z e‖ := by
    obtain ⟨m,M⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [M,pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (h e))
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) P).trans E

lemma face_radial_one_le (z : Internal→ℂ) (h : ∀e,‖z e‖<1) (e : Internal) :
    1≤faceRadial z e :=
  (one_le_inv₀ (sub_pos.mpr (h e))).mpr (by linarith only [norm_nonneg (z e)])

lemma cycle_radial_one_le (z : Internal→ℂ) (A : Internal→J→ℕ)
    (h : ∀j,‖multiplier z A j‖<1) (j : J) :
    1≤cycleRadial z A j :=
  (one_le_inv₀ (sub_pos.mpr (h j))).mpr (by linarith only [norm_nonneg (multiplier z A j)])

lemma radial_visit_bound (z : Internal→ℂ) (A : Internal→J→ℕ)
    (h : ∀e,‖z e‖<1) (e : Internal) (j : J) (hj : A e j≠0) :
    cycleRadial z A j≤faceRadial z e := by
  have H := multiplier_norm_visiting z (fun e=>(h e).le) A e j hj
  unfold cycleRadial faceRadial
  exact inv_anti₀ (sub_pos.mpr (h e)) (sub_le_sub_left H _)

def momentMass (k : ℕ) : ℝ :=
  ∑a∈range (k+1),(Nat.stirlingSecond k a:ℝ)*(a.factorial:ℝ)

lemma moment_mass_nonneg (k : ℕ) : 0≤momentMass k := by
  unfold momentMass
  positivity

lemma geometric_radial_bound (k : ℕ) (w : ℂ) (hw : ‖w‖<1) :
    ‖geometricMoment k w‖ ≤ momentMass k*((1-‖w‖)⁻¹)^(k+1) := by
  let δ:=1-‖w‖
  have δ0 : 0<δ := sub_pos.mpr hw
  have δ1 : δ≤1 := by unfold δ;linarith only [norm_nonneg w]
  have inv1 : 1≤δ⁻¹ := (one_le_inv₀ δ0).mpr δ1
  have sep : δ≤‖1-w‖ := by
    unfold δ
    have H := norm_sub_norm_le (1:ℂ) w
    simpa only [norm_one] using H
  apply (geom_moment_bound k δ δ0 w hw.le sep).trans
  unfold momentBound momentMass
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [div_eq_mul_inv,←inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ inv1 (by
    have H:=mem_range.mp hi;omega)) (by positivity)

def sectorRadialConstant (c : Internal→ℕ) (A : Internal→J→ℕ) : ℝ :=
  ∑σ:Selection J,‖coefficient c A σ‖*∏j,momentMass (multiplicity σ j)

theorem sector_radial_allocated (c : Internal→ℕ) (A : Internal→J→ℕ)
    (z : Internal→ℂ) (hz : ∀e,‖z e‖<1)
    (repr : J→Internal) (hinj : Function.Injective repr)
    (visited : ∀j,A (repr j) j≠0) :
    ‖sectorRational c A (multiplier z A)‖≤
      sectorRadialConstant c A * ∏e,(faceRadial z e)^4 := by
  have hW(j:J):‖multiplier z A j‖<1 :=
    (multiplier_norm_visiting z (fun e=>(hz e).le) A (repr j) j (visited j)).trans_lt (hz _)
  unfold sectorRational sectorRadialConstant
  apply (norm_sum_le _ _).trans
  rw [sum_mul]
  apply sum_le_sum
  intro σ _
  by_cases h : coefficient c A σ=0
  · simp [h]
  · rw [norm_mul,norm_prod,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ∏j,momentMass (multiplicity σ j)*(cycleRadial z A j)^(multiplicity σ j+1) :=
        prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>geometric_radial_bound _ _ (hW j))
      _ ≤ _ := by
        rw [prod_mul_distrib]
        apply mul_le_mul_of_nonneg_left _
          (prod_nonneg (fun j _=>moment_mass_nonneg _))
        exact allocated_moment_product c A (faceRadial z) (cycleRadial z A)
          (face_radial_one_le z hz) (cycle_radial_one_le z A hW)
          (fun e j=>radial_visit_bound z A hz e j) repr hinj visited σ h

def radialCutConstant : ℝ :=
  sectorRadialConstant (fun _=>0) apexA +
    ∑s:Fin 3,sectorRadialConstant (sectorC s) (sectorA s)

theorem cut_facewise_radial_majorant (z : Internal→ℂ) (hz : ∀e,‖z e‖<1) :
    ‖cutRational z‖≤radialCutConstant*∏e,(faceRadial z e)^4 := by
  unfold cutRational radialCutConstant
  rw [add_mul,sum_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · exact sector_radial_allocated _ _ _ hz apexFaceRepresentative apex_face_rep_inj apex_face_rep_visits
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro s _
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (face_monomial_unit z (fun e=>(hz e).le) _)).trans
    exact sector_radial_allocated _ _ _ hz (sectorFaceRepresentative s)
      (sector_face_rep_inj s) (sector_face_rep_visits s)

#print axioms allocated_moment_product
#print axioms cut_facewise_radial_majorant
end
end LQG.SpinFoam.Melon
