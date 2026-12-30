import LQG.Geometry.HalfSpinAngles

namespace LQG.Geometry.HingeDeficit
noncomputable section
open Matrix Finset
open LQG.Geometry.HalfSpinActual (B n)
open LQG.Canonical.CoarseTetra (Tt retained_nonzero)
open LQG.Geometry.AngleSpectral (interior)
open LQG.Geometry.HalfSpinAngles
open LQG.Geometry.FiniteLegLift (place action)

abbrev ProductBasis (m:ℕ) := Fin m→B
def productState (m:ℕ) (s:ProductBasis m) : ℂ := ∏ i,Tt (s i)
def localInterior (m:ℕ) (i:Fin m) := place (fun _ : Fin m=>B) i (interior n 0 1)

/-- The kinematical hinge angle sum on a finite tensor of selected tetrahedral
 intertwiners. The face labelling is fixed; imposing shared-face metric
 matching on quantum states is a further constraint, not built in here. -/
def deficit (m:ℕ) : Matrix (ProductBasis m) (ProductBasis m) ℂ :=
  ((2*Real.pi:ℝ):ℂ) • 1 - ∑ i,localInterior m i

def δ : ℝ := Real.pi-theta
def deficitValue (m:ℕ) : ℝ := 2*Real.pi-m*δ

theorem tensor_nonzero (m:ℕ) : productState m≠0 := by
  have hh : ∃ s:B,Tt s≠0 := by
    by_contra h
    push_neg at h
    exact retained_nonzero (funext h)
  obtain ⟨s,hs⟩:=hh
  intro h
  have he:=congrFun h (fun _=>s)
  simp [productState,hs] at he

theorem updated_product (m:ℕ) (i:Fin m) (s:ProductBasis m) (u:B) :
    productState m (Function.update s i u)=(∏ j∈univ.erase i,Tt (s j))*Tt u := by
  unfold productState
  rw [←prod_erase_mul univ (fun j=>Tt (Function.update s i u j)) (mem_univ i)]
  have hp : (∏ j∈univ.erase i,Tt (Function.update s i u j))=(∏ j∈univ.erase i,Tt (s j)) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hp,Function.update_self]

theorem local_eigen (m:ℕ) (i:Fin m) : localInterior m i*ᵥproductState m=(δ:ℂ) • productState m := by
  funext s
  unfold localInterior
  rw [action]
  simp_rw [updated_product]
  let p := ∏ j∈univ.erase i,Tt (s j)
  change (∑ u:B, interior n 0 1 (s i) u*(p*Tt u))=_
  have hp : p*Tt (s i)=productState m s := prod_erase_mul univ _ (mem_univ i)
  calc
    _ = p*(∑ u:B,interior n 0 1 (s i) u*Tt u) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      ring
    _ = p*((interior n 0 1*ᵥTt) (s i)) := rfl
    _ = _ := by
      rw [interior_Tt]
      simp only [Pi.smul_apply,smul_eq_mul,δ]
      rw [←hp]
      ring

theorem deficit_eigen (m:ℕ) : deficit m*ᵥproductState m=(deficitValue m:ℂ) • productState m := by
  rw [deficit,sub_mulVec,smul_mulVec,one_mulVec,sum_mulVec]
  simp_rw [local_eigen]
  funext s
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,deficitValue,nsmul_eq_mul]
  <;>ring

theorem theta_bounds : Real.pi/3<theta ∧ theta<Real.pi/2 := by
  have hπ : 0<Real.pi:=Real.pi_pos
  have hthird : Real.arccos (1/2)=Real.pi/3 := by
    rw [←Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith)
  have h₁ := Real.arccos_lt_arccos (x:=(1/3:ℝ)) (y:=1/2) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := Real.arccos_lt_arccos (x:=(0:ℝ)) (y:=1/3) (by norm_num) (by norm_num) (by norm_num)
  rw [hthird] at h₁
  rw [Real.arccos_zero] at h₂
  exact ⟨h₁,h₂⟩

theorem deficit_signs : 0<deficitValue 3 ∧ deficitValue 4<0 := by
  obtain ⟨h1,h2⟩:=theta_bounds
  unfold deficitValue δ
  push_cast
  constructor <;> linarith

theorem actual_positive_negative :
    (productState 3≠0 ∧ deficit 3*ᵥproductState 3=(deficitValue 3:ℂ) • productState 3 ∧ 0<deficitValue 3) ∧
    (productState 4≠0 ∧ deficit 4*ᵥproductState 4=(deficitValue 4:ℂ) • productState 4 ∧ deficitValue 4<0) :=
  ⟨⟨tensor_nonzero 3,deficit_eigen 3,deficit_signs.1⟩,⟨tensor_nonzero 4,deficit_eigen 4,deficit_signs.2⟩⟩

#print axioms local_eigen
#print axioms deficit_eigen
#print axioms deficit_signs
#print axioms actual_positive_negative
end
end LQG.Geometry.HingeDeficit
