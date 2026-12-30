import LQG.Geometry.ActualAL
import LQG.Geometry.GeneralGraspCasimir
import LQG.Geometry.ALVolumeSpectral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

namespace LQG.Geometry.VertexAreaGeneral
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.ActualAL LQG.Geometry.GeneralGraspCasimir
variable {ι : Type} [Fintype ι] [DecidableEq ι]
inductive Side | up | down | tangent deriving DecidableEq

def group (n : ι→ℕ) (sides : ι→Side) (s : Side) (a : Axis) : Mat (SpinBasis n) :=
  ∑ i ∈ univ.filter (fun i=>sides i=s), geomLegs n i a

def U (n : ι→ℕ) (sides : ι→Side) := group n sides .up
def D (n : ι→ℕ) (sides : ι→Side) := group n sides .down
def T (n : ι→ℕ) (sides : ι→Side) := group n sides .tangent

def diff (n : ι→ℕ) (sides : ι→Side) (a : Axis) : Mat (SpinBasis n) := U n sides a-D n sides a
def rad (n : ι→ℕ) (sides : ι→Side) := cas (diff n sides)

def area (κ : ℝ) (n : ι→ℕ) (sides : ι→Side) :=
  cfc (fun x:ℝ=>κ/2*Real.sqrt x) (rad n sides)

theorem group_herm (n : ι→ℕ) (sides : ι→Side) (s : Side) (a : Axis) :
    (group n sides s a)ᴴ=group n sides s a := by
  simp [group,conjTranspose_sum,legs_herm]
theorem diff_herm (n : ι→ℕ) (sides : ι→Side) (a : Axis) :
    (diff n sides a)ᴴ=diff n sides a := by
  simp [diff,U,D,conjTranspose_sub,group_herm]
theorem rad_nonnegative (n : ι→ℕ) (sides : ι→Side) : 0≤rad n sides := by
  have hh (a : Axis) : 0≤diff n sides a*diff n sides a := by
    have h := star_mul_self_nonneg (diff n sides a)
    change 0≤(diff n sides a)ᴴ*diff n sides a at h
    rwa [diff_herm] at h
  exact add_nonneg (add_nonneg (hh .x) (hh .y)) (hh .z)

theorem rad_hermitian (n : ι→ℕ) (sides : ι→Side) : (rad n sides).IsHermitian := by
  unfold Matrix.IsHermitian rad cas dot
  simp only [conjTranspose_add,conjTranspose_mul,diff_herm]

theorem partition_gauss (n : ι→ℕ) (sides : ι→Side) (a : Axis) :
    U n sides a+D n sides a+T n sides a = ∑ i, geomLegs n i a := by
  simp only [U,D,T,group,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases sides i <;> simp

theorem group_commute (n : ι→ℕ) (sides : ι→Side) (s t : Side) (hst : s≠t) (a b : Axis) :
    group n sides s a*group n sides t b = group n sides t b*group n sides s a := by
  classical
  simp only [group,Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := univ.filter (fun i=>sides i=s)) (t := univ.filter (fun j=>sides j=t))]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have hij : i≠j := by intro h; subst i; exact hst (hi'.symm.trans hj')
  exact legs_commute n i j hij a b

theorem diff_square_decompose {m : Type} [Fintype m] [DecidableEq m] (U D : Axis→Mat m) :
    cas (fun a=>U a-D a) = (2:ℂ) • cas U+(2:ℂ) • cas D-pairCas U D := by
  simp [cas,dot,pairCas,sub_mul,mul_sub,add_mul,mul_add,smul_add,two_smul]
  abel

theorem closure_square {m : Type} [Fintype m] [DecidableEq m] (A B : Mat m) (v : m→ℂ)
    (h : (A+B)*ᵥv=0) (hc : A*B=B*A) : (A*A)*ᵥv=(B*B)*ᵥv := by
  have hs : A*ᵥv=-(B*ᵥv) := by
    rw [add_mulVec,add_eq_zero_iff_eq_neg] at h; exact h
  calc
    _ = A*ᵥ(A*ᵥv) := by rw [mulVec_mulVec]
    _ = -(A*ᵥ(B*ᵥv)) := by rw [hs,mulVec_neg]
    _ = -((A*B)*ᵥv) := by rw [mulVec_mulVec]
    _ = -((B*A)*ᵥv) := by rw [hc]
    _ = -(B*ᵥ(A*ᵥv)) := by rw [mulVec_mulVec]
    _ = _ := by rw [hs,mulVec_neg,neg_neg,mulVec_mulVec]

theorem coupled_equals_tangent (n : ι→ℕ) (sides : ι→Side) (v : SpinBasis n→ℂ)
    (hv : gauss (geomLegs n) v) :
    pairCas (U n sides) (D n sides)*ᵥv=cas (T n sides)*ᵥv := by
  have h (a : Axis) :
      ((U n sides a+D n sides a)*(U n sides a+D n sides a))*ᵥv =
      (T n sides a*T n sides a)*ᵥv := by
    apply closure_square
    · rw [partition_gauss]; exact hv a
    · simp only [add_mul,mul_add,U,D,T]
      rw [group_commute n sides .up .tangent (by decide),
        group_commute n sides .down .tangent (by decide)]
  simp only [pairCas,cas,dot,add_mulVec,h]

theorem linked_rad (n : ι→ℕ) (sides : ι→Side) (v : SpinBasis n→ℂ)
    (hv : gauss (geomLegs n) v)
    (u d t : ℝ)
    (hu : cas (U n sides)*ᵥv=(u:ℂ) • v)
    (hd : cas (D n sides)*ᵥv=(d:ℂ) • v)
    (ht : cas (T n sides)*ᵥv=(t:ℂ) • v) :
    rad n sides*ᵥv=((2*u+2*d-t:ℝ):ℂ) • v := by
  unfold rad diff
  rw [diff_square_decompose,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,hu,hd,
      coupled_equals_tangent n sides v hv,ht,smul_smul,smul_smul,←add_smul,←sub_smul]
  push_cast <;> rfl

theorem linked_area (κ : ℝ) (n : ι→ℕ) (sides : ι→Side) (v : SpinBasis n→ℂ)
    (hv : gauss (geomLegs n) v)
    (u d t : ℝ)
    (hu : cas (U n sides)*ᵥv=(u:ℂ) • v)
    (hd : cas (D n sides)*ᵥv=(d:ℂ) • v)
    (ht : cas (T n sides)*ᵥv=(t:ℂ) • v) :
    area κ n sides*ᵥv=((κ/2*Real.sqrt (2*u+2*d-t):ℝ):ℂ) • v := by
  unfold area
  rw [(rad_hermitian n sides).cfc_eq]
  exact ALVolumeSpectral.function_on_eigen _ _ _ _ _ (linked_rad n sides v hv u d t hu hd ht)

#print axioms rad_nonnegative
#print axioms partition_gauss
#print axioms group_commute
#print axioms diff_square_decompose
#print axioms coupled_equals_tangent
#print axioms linked_rad
#print axioms linked_area
theorem area_positive (κ : ℝ) (hk : 0≤κ) (n : ι→ℕ) (sides : ι→Side) : 0≤area κ n sides := by
  unfold area
  exact cfc_nonneg (fun x _ => mul_nonneg (by positivity) (Real.sqrt_nonneg x))

theorem exact_area_square (κ : ℝ) (n : ι→ℕ) (sides : ι→Side) :
    area κ n sides * area κ n sides = (κ^2/4:ℝ) • rad n sides := by
  unfold area
  rw [← cfc_mul (fun x:ℝ=>κ/2*Real.sqrt x) (fun x:ℝ=>κ/2*Real.sqrt x) (rad n sides) (by fun_prop) (by fun_prop)]
  calc
    _ = cfc (fun x:ℝ => (κ^2/4)*x) (rad n sides) := by
      apply cfc_congr
      intro x hx
      have hpos := spectrum_nonneg_of_nonneg (rad_nonnegative n sides) hx
      calc
        _ = κ^2/4*(Real.sqrt x)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hpos]
    _ = _ := cfc_const_mul_id _ _ (rad_hermitian n sides).isSelfAdjoint

theorem group_rot (n : ι→ℕ) (sides : ι→Side) (s : Side) (a b : Axis) :
    br (∑ k, geomLegs n k a) (group n sides s b)=rot a b (group n sides s) := by
  let G : Mat (SpinBasis n) := ∑ k, geomLegs n k a
  have h (i : ι) : br G (geomLegs n i b)=rot a b (geomLegs n i) :=
    LQG.Geometry.FiniteLegGauss.total_br (dim n) (fun k=>LQG.Geometry.SpinParity.localSpin (n k))
      (fun k=>local_lie (n k)) i a b
  have hs : br G (group n sides s b)=∑ i∈univ.filter (fun i=>sides i=s), br G (geomLegs n i b) := by
    simp only [group,br,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  change br G (group n sides s b)=_
  rw [hs]
  simp_rw [h]
  cases a <;>cases b <;> simp [rot,group,Finset.smul_sum,Finset.sum_neg_distrib]

theorem diff_rot (n : ι→ℕ) (sides : ι→Side) (a b : Axis) :
    br (∑ k, geomLegs n k a) (diff n sides b)=rot a b (diff n sides) := by
  simp only [diff,U,D,br_sub,group_rot]
  cases a <;>cases b <;> simp [rot,diff,U,D,smul_sub,neg_sub] <;> abel

theorem rad_commutes (n : ι→ℕ) (sides : ι→Side) (a : Axis) :
    Commute (rad n sides) (∑ k, geomLegs n k a) := by
  have prod (A B C : Mat (SpinBasis n)) : br A (B*C)=br A B*C+B*br A C := by unfold br; noncomm_ring
  have h : br (∑ k, geomLegs n k a) (rad n sides)=0 := by
    cases a <;>
      simp only [rad,cas,dot,br_add,prod,diff_rot,rot,neg_mul,mul_neg,
          zero_mul,mul_zero,smul_mul_assoc,mul_smul_comm,neg_zero,zero_add,add_zero] <;> abel
  exact (sub_eq_zero.mp h).symm

theorem area_closed (κ : ℝ) (n : ι→ℕ) (sides : ι→Side) (v : SpinBasis n→ℂ) (hv : gauss (geomLegs n) v) :
    gauss (geomLegs n) (area κ n sides*ᵥv) := by
  intro a
  have hc := (rad_commutes n sides a).cfc_real (fun x:ℝ=>κ/2*Real.sqrt x)
  unfold area
  rw [mulVec_mulVec,← hc.eq,← mulVec_mulVec,hv a,mulVec_zero]

#print axioms area_positive
#print axioms exact_area_square
#print axioms group_rot
#print axioms diff_rot
#print axioms rad_commutes
#print axioms area_closed
end
end LQG.Geometry.VertexAreaGeneral
